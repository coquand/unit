module

public import Unit.Units
public import Unit.Parse
public import Unit.Resolve

/-!
# Unit: a Lean port of the seg checker

A deep embedding of seg, the dependent type theory of this repository,
together with its checker. This is a port of the Haskell implementation
(`src/Seg.hs`, `src/SegParse.hs`, `src/Term.hs`, `src/Level.hs`).

The pipeline runs in this order:

* `Unit.Lexer` pre-lexes the source text.
* `Unit.Grammar` parses it with Lean syntax categories.
* `Unit.Parse` turns the parse into the raw syntax of `Unit.Raw`.
* `Unit.Resolve` resolves names into the core syntax of `Unit.Syntax`.
* `Unit.Units` checks the units of a file. It is built on:
  * evaluation into values (`Unit.Value`, `Unit.Eval`);
  * conversion (`Unit.Conv`);
  * type checking (`Unit.Check`, `Unit.Context`);
  * filling hidden arguments (`Unit.Fill`);
  * read-back and printing (`Unit.Quote`, `Unit.Pretty`);
  * universe levels (`Unit.Level`).

The executable `seg` (`Main.lean`) runs the checker on `.seg` files.
-/
