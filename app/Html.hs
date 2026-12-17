{-# LANGUAGE ScopedTypeVariables #-}
-- seg-html DIR/Top.seg OUTDIR
--
-- A browsable rendering of a development, in the manner of Agda's --html:
-- every file Top.seg imports (at any depth) becomes OUTDIR/F.html, its text
-- exactly as written, with keywords and comments highlighted and every
-- name the resolver resolves to a declaration linked to that declaration.
-- The links come from the checker's own resolver (SegParse.xrefLog), not
-- from a second reading of the scoping rules.
--
-- Occurrences: the parser records an occurrence as the number of tokens
-- left in its file.  Here each file's occurrences are shifted by
-- f * 10^7 (f the file's number), so that one resolution of the whole
-- program places every occurrence in its file.

module Main where

import SegParse
import Data.Data
import Data.Char (isAlpha, isDigit, isSpace)
import Data.IORef
import Data.List (intercalate)
import qualified Data.Map.Strict as M
import System.Environment (getArgs)
import System.Directory (createDirectoryIfMissing, doesFileExist)
import System.Exit (exitFailure)
import Control.Exception (evaluate)

stride :: Int
stride = 10000000

-- shift every occurrence of a parsed file (all Int fields of the raw
-- syntax are occurrences; -1 means none)
shift :: forall a. Data a => Int -> a -> a
shift k x = case cast x of
  Just (n :: Int) | n >= 0 -> maybe x id (cast (n + k))
                  | otherwise -> x
  Nothing -> gmapT (shift k) x

data File = File { fName :: String, fNum :: Int, fSrc :: String }

-- expand imports as the checker does (depth first, each file once); a
-- file becomes  module F { .. }  declared at occurrence 0 of its file
expandAll :: FilePath -> String -> IO ([RUnit], [File])
expandAll dir top = do
  files <- newIORef []
  let load x = do
        fs <- readIORef files
        let n = length fs + 1
        src <- readFile (dir ++ "/" ++ x ++ ".seg")
        writeIORef files (fs ++ [File x n src])
        case parseUnits src of
          Left msg -> putStrLn ("in " ++ x ++ ".seg: " ++ msg) >> exitFailure
          Right us -> return (shift (n * stride) us, n)
      go u = case u of
        RImport x -> do
          seen <- fmap (map fName) (readIORef files)
          if x `elem` seen then return [] else do
            (us, n) <- load x
            us' <- fmap concat (mapM go us)
            return [RModuleO (n * stride) False x [] us']
        RModuleO o k x tel us -> do us' <- fmap concat (mapM go us)
                                    return [RModuleO o k x tel us']
        _ -> return [u]
  (us0, _) <- load top
  us <- fmap concat (mapM go us0)
  fs <- readIORef files
  return (us, fs)

------------------------------------------------------------------------
-- The text of a file as pieces: whitespace, comments and tokens, with
-- the same tokenisation as SegParse.lexer (checked against it).

data Piece = PSpace String | PComment String | PTok Tok String

symbolsH :: [String]
symbolsH = ["->", "\\/", "<=", ":=", ".1", ".2", "(", ")", "{", "}", "[", "]", ";", ",",
            ":", "=", "\\", "|", "*", "#", "@", "<", ">", "+"]

pieces :: String -> [Piece]
pieces [] = []
pieces s@(c : cs)
  | isSpace c = let (w, r) = span isSpace s in PSpace w : pieces r
  | c == '-', take 1 cs == "-" = let (w, r) = break (== '\n') s in PComment w : pieces r
  | take 2 s == "{-" = let (w, r) = block (0 :: Int) (drop 2 s) "-{" in PComment w : pieces r
  | c == '.', (d : _) <- cs, isAlpha d || d == '_' =
      let (w, r) = ident1 cs in PTok (TProj w) ('.' : w) : pieces r
  | isAlpha c || c == '_' = let (w, r) = ident1 s in PTok (TId w) w : pieces r
  | otherwise = case [ sy | sy <- symbolsH, take (length sy) s == sy ] of
      (sy : _) -> PTok (TSym sy) sy : pieces (drop (length sy) s)
      [] -> [PSpace s]
 where
  isIdent x = isAlpha x || isDigit x || x == '_' || x == '\''
  ident1 t = case span isIdent t of
    (w, '-' : d : rest) | isIdent d -> let (w', rest') = ident1 (d : rest)
                                       in (w ++ "-" ++ w', rest')
    (w, rest) -> (w, rest)
  block _ [] acc = (reverse acc, [])
  block n t acc
    | take 2 t == "-}" = if n == 0 then (reverse ('}' : '-' : acc), drop 2 t)
                                   else block (n - 1) (drop 2 t) ('}' : '-' : acc)
    | take 2 t == "{-" = block (n + 1) (drop 2 t) ('-' : '{' : acc)
    | otherwise = block n (tail t) (head t : acc)

toks :: [Piece] -> [(Tok, Int)]
toks ps = [ (t, i) | (i, PTok t _) <- zip [0 ..] ps ]

-- the labels of the data declarations: data D tel [: A] = c .. | c .. ;
dataLabels :: [(Tok, Int)] -> [(String, Int)]
dataLabels ts = case ts of
  [] -> []
  (TId "data", _) : rest -> let (body, rest') = afterEq rest in labelsIn body ++ dataLabels rest'
  _ : rest -> dataLabels rest
 where
  -- skip to the = at depth 0, then take the tokens up to the ; at depth 0
  afterEq = go (0 :: Int)
   where go d xs = case xs of
           [] -> ([], [])
           (TSym s, _) : r | s `elem` ["(", "{", "["] -> go (d + 1) r
                           | s `elem` [")", "}", "]"] -> go (d - 1) r
                           | s == "=" && d == 0 -> upto (0 :: Int) r []
           _ : r -> go d r
         upto d xs acc = case xs of
           [] -> (reverse acc, [])
           x@(TSym s, _) : r | s `elem` ["(", "{", "["] -> upto (d + 1) r (x : acc)
                             | s `elem` [")", "}", "]"] -> if d == 0 then (reverse acc, xs) else upto (d - 1) r (x : acc)
                             | s == ";" && d == 0 -> (reverse acc, r)
           x : r -> upto d r (x : acc)
  labelsIn body = case body of
    (TId c, p) : r -> (c, p) : labelsIn (dropTo r)
    _ -> []
  dropTo = go (0 :: Int)
   where go d xs = case xs of
           [] -> []
           (TSym s, _) : r | s `elem` ["(", "{", "["] -> go (d + 1) r
                           | s `elem` [")", "}", "]"] -> go (d - 1) r
                           | s == "|" && d == 0 -> r
           _ : r -> go d r

-- the labels heading the branches of split blocks: a stack of the open
-- brackets, each marked when it is the block of a split
splitHeads :: [(Tok, Int)] -> [(String, Int)]
splitHeads = go []
 where
  go st xs = case xs of
    [] -> []
    (TId "split", _) : (TSym "{", _) : r -> branch r ++ go (True : st) r
    (TSym s, _) : r
      | s `elem` ["(", "{", "["] -> go (False : st) r
      | s `elem` [")", "}", "]"] -> go (drop 1 st) r
      | s == ";", (True : _) <- st -> branch r ++ go st r
    _ : r -> go st r
  branch xs = case xs of
    (TId c, p) : _ | c `notElem` keywordsH -> [(c, p)]
    _ -> []

keywordsH :: [String]
keywordsH = ["data", "split", "where", "let", "in", "U", "Id", "refl", "idJ",
             "opaque", "transparent", "transparent_all", "module", "record", "open", "import",
             "level", "constraint", "new", "calc", "normal", "type", "fails", "conv"]

------------------------------------------------------------------------

esc :: String -> String
esc = concatMap e
 where e '<' = "&lt;"; e '>' = "&gt;"; e '&' = "&amp;"; e '"' = "&quot;"; e c = [c]

main :: IO ()
main = do
  args <- getArgs
  (top, out) <- case args of
    [t, o] -> return (t, o)
    _ -> putStrLn "usage: seg-html DIR/Top.seg OUTDIR" >> exitFailure
  let dir = case reverse (dropWhile (/= '/') (reverse top)) of { "" -> "."; d -> d }
      topName = reverse (takeWhile (/= '.') (drop 4 (reverse (reverse (takeWhile (/= '/') (reverse top))))))
  xrefOn
  (us, files) <- expandAll dir (takeWhile (/= '.') (reverse (takeWhile (/= '/') (reverse top))))
  _ <- return topName
  case resolveProgram us of
    Left msg -> putStrLn ("SCOPE ERROR\n" ++ msg) >> exitFailure
    Right res -> evaluate (length (show res)) >> return ()
  logs <- xrefLog
  -- per file: pieces, token positions (index -> piece index)
  let info = M.fromList
        [ (fNum f, (f, ps, ntok, tokPiece))
        | f <- files
        , let ps = pieces (fSrc f)
              tokPiece = [ i | (i, PTok _ _) <- zip [0 :: Int ..] ps ]
              ntok = length tokPiece ]
  -- check the tokenisation against the parser's
  mapM_ (\f -> case lexer (fSrc f) of
            Right ts | (_, _, n, _) <- info M.! fNum f, length ts == n -> return ()
            _ -> putStrLn ("tokenisation mismatch in " ++ fName f) >> exitFailure) files
  -- an occurrence as (file, piece index)
  let place g = do
        let (fn, l) = g `divMod` stride
        (f, ps, n, tp) <- M.lookup fn info
        if l == 0 then Just (fn, -1) else do
          let k = n - l
          if k < 0 || k >= n then Nothing else do
            let p = tp !! k
            -- a data declaration is recorded at its keyword: the name follows
            case ps !! p of
              PTok (TId "data") _ -> Just (fn, tp !! (k + 1))
              _ -> let _ = f in Just (fn, p)
      -- constructors: declared in a data declaration (after = and each |
      -- at depth 0), used in terms (the resolver) and as split patterns
      -- (after the { or ; of a split block); linked only when the label
      -- is declared once
      labelDecls = M.fromListWith (++)
        [ ("%con:" ++ x, [(fNum f, p)]) | f <- files
        , let (_, ps, _, _) = info M.! fNum f
        , (x, p) <- dataLabels (toks ps) ]
      conDecls = M.map head (M.filter ((== 1) . length) labelDecls)
      patRefs = [ ((fNum f, p), "%con:" ++ x) | f <- files
                , let (_, ps, _, _) = info M.! fNum f
                , (x, p) <- splitHeads (toks ps) ]
      decls = M.union (M.fromList [ (i, pl) | (0, g, i) <- logs, Just pl <- [place g] ]) conDecls
      declAt = M.fromList [ (pl, i) | (i, pl) <- M.toList decls ]
      refs = M.fromList ([ (pl, (i, tgt)) | (pl, i) <- patRefs, Just tgt <- [M.lookup i decls] ]
                      ++ [ (pl, (i, tgt)) | (1, g, i) <- logs, Just pl <- [place g]
                                          , Just tgt <- [M.lookup i decls] ])
      fileOf n = fName (let (f, _, _, _) = info M.! n in f)
      href (fn, p) = fileOf fn ++ ".html" ++ (if p < 0 then "" else "#" ++ show p)
      shortId i = case i of
        '%' : 'c' : 'o' : 'n' : ':' : x -> "constructor " ++ x
        _ -> takeWhile (/= '#') i
  createDirectoryIfMissing True out
  let names = map fName files
  mapM_ (\f -> do
    let (_, ps, _, _) = info M.! fNum f
        render (p, pc) = case pc of
          PSpace w -> esc w
          PComment w -> "<span class=\"c\">" ++ esc w ++ "</span>"
          PTok t w
            | Just i <- M.lookup (fNum f, p) declAt ->
                "<a id=\"" ++ show p ++ "\" class=\"d\" href=\"#" ++ show p ++ "\" title=\""
                ++ esc (shortId i) ++ "\">" ++ esc w ++ "</a>"
            | Just (i, tgt) <- M.lookup (fNum f, p) refs ->
                "<a class=\"r\" href=\"" ++ href tgt ++ "\" title=\"" ++ esc (shortId i) ++ "\">"
                ++ esc w ++ "</a>"
            | TId x <- t, x `elem` names, p > 0, PTok (TId "import") _ <- prevTok p ->
                "<a class=\"r\" href=\"" ++ x ++ ".html\">" ++ esc w ++ "</a>"
            | TId x <- t, x `elem` keywordsH -> "<span class=\"k\">" ++ esc w ++ "</span>"
            | TSym _ <- t -> "<span class=\"s\">" ++ esc w ++ "</span>"
            | otherwise -> esc w
        prevTok p = head ([ q | (j, q@(PTok _ _)) <- reverse (take p (zip [0 :: Int ..] ps)), j < p ] ++ [PSpace ""])
        body = concatMap render (zip [0 ..] ps)
    writeFile (out ++ "/" ++ fName f ++ ".html") (page (fName f ++ ".seg") (nav names (fName f)) body)) files
  let dirName = reverse (takeWhile (/= '/') (drop 1 (reverse dir)))
  readme <- do e <- doesFileExist (dir ++ "/README.txt")
               if e then readFile (dir ++ "/README.txt") else return ""
  let fileList = concat [ "<li><a href=\"" ++ x ++ ".html\">" ++ x ++ "</a></li>" | x <- names ]
  writeFile (out ++ "/index.html") (pageRaw (dirName ++ " (Unit)") ("<p>A browsable rendering of the Unit development <b>" ++ esc dirName
       ++ "</b>.  Every name is linked to its declaration, as resolved by the checker; hovering shows its full name.</p>"
       ++ "<h1>Files, in import order</h1><ul class=\"files\">"
       ++ fileList ++ "</ul>" ++ (if null readme then "" else "<h1>README.txt</h1><pre>" ++ linkNames names (esc readme) ++ "</pre>")))
  putStrLn ("wrote " ++ show (length files) ++ " files, " ++ show (M.size refs) ++ " links, to " ++ out)

-- the words of a text that name a file of the development, linked
linkNames :: [String] -> String -> String
linkNames names = go
 where
  go [] = []
  go t@(c : cs)
    | isAlpha c = let (w, r) = span (\x -> isAlpha x || isDigit x) t
                  in (if w `elem` names then "<a href=\"" ++ w ++ ".html\">" ++ w ++ "</a>" else w) ++ go r
    | otherwise = c : go cs

nav :: [String] -> String -> String
nav names cur = "<nav><a href=\"index.html\">index</a> · "
  ++ intercalate " · " [ if x == cur then "<b>" ++ x ++ "</b>" else "<a href=\"" ++ x ++ ".html\">" ++ x ++ "</a>" | x <- names ]
  ++ "</nav>"

page :: String -> String -> String -> String
page title navHtml body = pageRaw title (navHtml ++ "<h1>" ++ esc title ++ "</h1><pre class=\"seg\">" ++ body ++ "</pre>")

pageRaw :: String -> String -> String
pageRaw title body = unlines
  [ "<!DOCTYPE html>"
  , "<html><head><meta charset=\"utf-8\"><meta name=\"viewport\" content=\"width=device-width, initial-scale=1\"><title>" ++ esc title ++ "</title>"
  , "<meta name=\"claude:search\" content=\"Source code browser for a formal proof development in the Unit proof checker, with syntax highlighting. Every name links to its declaration, like Agda's HTML rendering of a library. Monospace listings, one page per file, with an index of files.\">"
  , "<style>"
  , ":root { color-scheme: light dark; --bg: light-dark(#ffffff, #1b1d21); --ink: light-dark(#111111, #dedede);"
  , "  --link: light-dark(#0000cd, #84b4ff); --kw: light-dark(#cd6600, #f0a050); --com: light-dark(#b22222, #e88080);"
  , "  --sym: light-dark(#444444, #b8b8b8); --hl: light-dark(#ffe680, #5a4a10); }"
  , ":root[data-theme=light] { color-scheme: light } :root[data-theme=dark] { color-scheme: dark }"
  , "body { margin: 0; padding: 16px 24px; background: var(--bg); color: var(--ink); font: 16px/1.5 system-ui, sans-serif; }"
  , "nav { font-size: 14px; line-height: 1.7; margin-bottom: 12px; } nav a, p a, li a { color: var(--link); }"
  , "h1 { font-size: 22px; margin: 16px 0 8px; }"
  , "pre { overflow-x: auto; font-family: Menlo, 'DejaVu Sans Mono', monospace; font-size: 14px; line-height: 1.35; }"
  , "pre a { text-decoration: none; color: var(--link); } pre a.r:hover { text-decoration: underline; }"
  , "pre a.d { font-weight: bold; } :target { background: var(--hl); }"
  , ".k { color: var(--kw); } .c { color: var(--com); } .s { color: var(--sym); }"
  , "</style></head><body>"
  , body
  , "</body></html>" ]
