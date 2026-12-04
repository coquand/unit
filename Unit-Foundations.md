# Unit inside Lean

A reading guide and correctness review of [siddhartha-gadgil/unit](https://github.com/siddhartha-gadgil/unit/tree/e5fb6eb59e44174b782c563942facdcf8565dc4a), commit `e5fb6eb59e44174b782c563942facdcf8565dc4a`, with Lean 4.36.0. The companion `Foundations.lean` runs from the root of that checkout. Code extracts below refer to the original commit. The proposed repair is separate.

**Main finding.** The implementation follows the expected rules in the examples examined, including the full integer quotient. I found a false positive in the universe solver, reproducible through the ordinary file checker. Section 10 gives the countermodel and repair. The defect has since been fixed in commit [`61b56df1`](https://github.com/siddhartha-gadgil/unit/commit/61b56df1). Section 9 describes a separate precondition on metaprogrammatic use.

## 1. What is embedded?

There are three different claims one might prove.

1. A Lean expression such as `Unit.Exp.idT a x y` is well formed as Lean data.
2. Unit derives the judgement that this expression is a type in an appropriate context.
3. The implementation accepts only derivable judgements.

Lean's kernel checks the first when it checks the program. The executable reports whether its algorithms accept individual instances of the second. The third needs an independent specification and a soundness proof. The repository implements the algorithms. I found no such general proof for this checker.

In particular, `Unit.Exp.idT` is a constructor of a Lean inductive type. It can encode paths with nontrivial higher structure despite the proof irrelevance of Lean's own `Eq`. Lean never has to equate these notions. When a Unit module assumes univalence, its conclusions are judgements in a context containing that assumption.

## 2. Syntax, contexts and judgements

The source passes through [raw syntax](https://github.com/siddhartha-gadgil/unit/blob/e5fb6eb59e44174b782c563942facdcf8565dc4a/Unit/Raw.lean), [resolution](https://github.com/siddhartha-gadgil/unit/blob/e5fb6eb59e44174b782c563942facdcf8565dc4a/Unit/Resolve.lean), [core syntax](https://github.com/siddhartha-gadgil/unit/blob/e5fb6eb59e44174b782c563942facdcf8565dc4a/Unit/Syntax.lean), [filling](https://github.com/siddhartha-gadgil/unit/blob/e5fb6eb59e44174b782c563942facdcf8565dc4a/Unit/Fill.lean) and checking. The implementations of filling and checking are interleaved at declaration boundaries. Here are the main objects.

| Mathematical role | Lean implementation |
|---|---|
| Terms and types | `Unit.Exp`, a single untyped syntax |
| Declaration or hypothesis | `Decl.defn` or `Decl.par` |
| Telescope or program | Ordered declarations, with `Grp` providing indexed lookup |
| Context Γ | `Cx`, including environment, variable types, level theory, locks and declaration ranks |
| Substitution | Environments and application of closures |
| Semantic values | `Val`, including closures, fresh generic variables, blocked expressions and error values |
| Checking Γ ⊢ t ⇐ A | `check fuel cx e expectedValue` |
| Inference Γ ⊢ t ⇒ A | `infer fuel cx e` |
| Conversion | `conv fuel cx.cc v w` |

A selection of constructor signatures from the actual mutually inductive syntax follows.

```lean
| U (l : Lv)
| var (x : String)
| app (a b : Exp)
| lam (x : String) (b : Exp)
| pi (x : String) (a b : Exp)
| letE (g : Grp) (b : Exp)
| sum (t : String) (ix : List (String × Exp)) (cs : List Label)
| con (c : String) (as : List Exp)
| split (t : String) (k : Int) (bs : List Branch) (on : SplitOn)
| sig (x : String) (a b : Exp)
| pair (a b : Exp)
| fst (a : Exp)
| snd (a : Exp)
| proj (a : Exp) (l : String)
| idT (a x y : Exp)
| refl (a : Exp)
| idJ (a x c d y p : Exp)
| lpi (x : String) (a : Exp)
| llam (x : String) (a : Exp)
| lapp (a : Exp) (l : Lv)
| cpi (cs : List Cs) (a : Exp)
| acc (m : MExp) (x : String)
```

Names are strings, including generated identifiers. Resolution disambiguates declarations and numbers syntactic occurrences. The identifiers on sums and splits matter in conversion. Generating fresh identifiers and respecting scope are substantive requirements for a translator.

The typing algorithm is bidirectional. A lambda can omit its domain because the checker already knows the expected Π-type. A constructor can similarly be checked against a known sum. Conversely, an application can synthesize its result type from the type of its function. See [Check.lean](https://github.com/siddhartha-gadgil/unit/blob/e5fb6eb59e44174b782c563942facdcf8565dc4a/Unit/Check.lean) and [Context.lean](https://github.com/siddhartha-gadgil/unit/blob/e5fb6eb59e44174b782c563942facdcf8565dc4a/Unit/Context.lean).

## 3. Universes

The ordinary small universes are cumulative Russell universes. Given $A:U_i$, one uses $A$ directly as a type. The judgement $U_i:U_{i+1}$ increments the level. A Π or Σ with domain in $U_i$ and fibres in $U_j$ can be formed in $U_{i\vee j}$. Here are the inference branches.

```lean
| .U l => do
  checkLv cx l
  pure (.U (evalLv cx.env l).suc)
| .pi x a b => do
  let la ← inferSort fuel cx a
  let lb ← inferSort fuel (cx.extVar x (cx.ev a)).1 b
  pure (.U (Lvl.max la lb))
| .sig x a b => do
  let la ← inferSort fuel cx a
  let lb ← inferSort fuel (cx.extVar x (cx.ev a)).1 b
  pure (.U (Lvl.max la lb))
```

`Lv` represents symbolic syntax with zero, variables, successor and join. `Lvl` represents a normalized join of offset variables. The [level solver](https://github.com/siddhartha-gadgil/unit/blob/e5fb6eb59e44174b782c563942facdcf8565dc4a/Unit/Level.lean) also handles hypotheses about inequalities. `sub` checks directional cumulativity when comparing outer universes. Ordinary conversion of universes requires level equality. General checking against a known universe also has structural rules for products and sums.

An important distinction in the implementation is between `checkType`, which checks that an expression is a type, and `inferSort`, which requires a small type and returns a level. Unit permits large types such as products over levels. The forms `.lpi`, `.llam` and `.lapp` implement level abstraction and application. Constraint products support hypotheses about levels. There is no special impredicative sort for propositions.

## 4. Products, pairs and substitution

Suppose $f:\prod_{x:A}B(x)$ and $a:A$. The inferred type of $f(a)$ is $B(a)$. Here is the implementation.

```lean
| .app f a => do
  let tf ← inferD fuel cx f
  match cx.force tf with
  | .pi ta x b r => do
    check fuel cx a ta
    pure (capp fuel x b r (cx.ev a))
  | t' => failWith ("not a function: " ++ pretty f ++ "\n  it has type " ++ cx.showV t')
```

The value `.pi ta x b r` contains the domain value, bound name, unevaluated codomain and its lexical environment. `capp` evaluates that codomain after extending the environment. This realizes substitution without rebuilding $B$ as a syntax tree.

```lean
def capp (fuel : Nat) (x : String) (b : Exp) (r : Env) (v : Val) : Val :=
  match fuel with
  | 0 => .err "out of fuel"
  | fuel + 1 =>
    eval fuel (.var r x v) b
```

Conversely, to check $\lambda x.t$ at a Π-type, the checker introduces a fresh generic value and uses it in both the body context and the expected codomain. To check $(a,b)$ against a Σ-type, it substitutes the first component into the second component's type.

```lean
| .lam x b, .pi a y bb r =>
  let (cx', v) := cx.extVar x a
  check fuel cx' b (capp fuel y bb r v)
| .pair a b, .sig ta y bb r => do
  check fuel cx a ta
  check fuel cx b (capp fuel y bb r (cx.ev a))
```

The second projection consequently has type $B(\pi_1 u)$. The evaluator reduces projections on pairs and retains a projection if the argument is blocked.

The following are genuine Lean theorems from the companion, universally quantified over values. The two units of fuel in the fourth theorem pay for `vapp` and `capp`. These equations are local properties of the implementation.

```lean
theorem J_beta (A x C d : Val) : vidj A x C d x (.refl x) = d := by rfl
theorem fst_beta (a b : Val) : vfst (.pair a b) = a := by rfl
theorem snd_beta (a b : Val) : vsnd (.pair a b) = b := by rfl
theorem lambda_beta (k : Nat) (x : String) (b : Exp) (r : Env) (v : Val) :
    vapp (k+2) (.lam x b r) v = eval k (.var r x v) b := by
  rw [vapp, capp]
```

## 5. Identity types and conversion

There are two judgements in play. Conversion $s\equiv t$ is tested by the implementation. The identity type $\mathrm{Id}_A(s,t)$ is an expression in Unit and can be inhabited even when conversion fails.

For $x:A$, the eliminator takes a family $C(y,p)$ for $y:A$ and $p:x=y$, and $d:C(x,\mathrm{refl}_x)$. Its result at $y,p$ has type $C(y,p)$. Here is the actual inference rule.

```lean
| .idJ a x c d y p => do
  let _ ← inferSort fuel cx a
  let va := cx.ev a
  let vx := cx.ev x
  check fuel cx x va
  checkMotive fuel cx c va vx
  let vc := cx.ev c
  check fuel cx d (vapp fuel (vapp fuel vc vx) (.refl vx))
  check fuel cx y va
  check fuel cx p (.idT va vx (cx.ev y))
  pure (vapp fuel (vapp fuel vc (cx.ev y)) (cx.ev p))
```

The separate `checkMotive` checks the two binders and the family. Evaluation gives the computation rule.

```lean
def vidj (a x c d y p : Val) : Val :=
  match p with
  | .refl _ => d
  | _ => .idJ a x c d y p
```

When the path only reduces to reflexivity after unfolding a definition, `whnfC` in [Conv.lean](https://github.com/siddhartha-gadgil/unit/blob/e5fb6eb59e44174b782c563942facdcf8565dc4a/Unit/Conv.lean) revisits the blocked eliminator. In particular an arbitrary variable $p:x=x$ does not reduce to reflexivity. There is no general K rule in this branch.

For symmetry take $C(z,q)=(z=x)$ and $d=\mathrm{refl}_x$. Here is the full proof expressed as Lean data.

```lean
def syTy : Exp := .pi "A" (.U .zero) (.pi "x" (.var "A") (.pi "y" (.var "A")
  (.pi "p" (.idT (.var "A") (.var "x") (.var "y"))
    (.idT (.var "A") (.var "y") (.var "x")))))
def sy : Exp := .lam "A" (.lam "x" (.lam "y" (.lam "p"
  (.idJ (.var "A") (.var "x")
    (.lam "z" (.lam "q" (.idT (.var "A") (.var "z") (.var "x"))))
    (.refl (.var "x")) (.var "y") (.var "p")))))
```

For transport along $p:x=y$, take $C(z,q)=P(z)$ and $d=u:P(x)$. For congruence under $f$, take $C(z,q)=(f(x)=f(z))$. This is how [Prelude.seg](https://github.com/siddhartha-gadgil/unit/blob/e5fb6eb59e44174b782c563942facdcf8565dc4a/core/Prelude.seg) builds the elementary path calculus.

Conversion compares shared names and arguments first. When definitions block comparison, `headStep` uses their declaration ranks and unfolds the later one first if both ranks are known and unequal. Closures are compared at a common fresh generic. There are η comparisons for functions, pairs and records. Locks can restrict unfolding. This explains why testing syntactic equality of quoted normal forms would miss important aspects of the implementation.

## 6. Inductive families and recursion

Unit represents an inductive declaration using `.sum` and a list of `Label` values giving constructor telescopes and target indices. Constructor applications use `.con`. Elimination uses `.split`. A `Branch` binds pattern variables and explicitly named recursive results. `RecR` records where a recursive result comes from, its functional arity, its indices and its name.

For example, here is the first half of the companion's source example.

```text
level l ;
data Nat = zero | suc (n : Nat) ;
plus : Nat -> Nat -> Nat = split {
  zero -> \ n -> n ;
  suc m | r -> \ n -> suc (r n) } ;
ap (A B : U l) (f : A -> B) (x y : A) (p : Id A x y) :
  Id B (f x) (f y) =
  idJ A x (\ z q -> Id B (f x) (f z)) (refl (f x)) y p ;
left (n : Nat) : Id Nat (plus zero n) n = refl n ;
#fails { rightBad (n : Nat) : Id Nat (plus n zero) n = refl n ; } ;
right : (n : Nat) -> Id Nat (plus n zero) n = split {
  zero -> refl zero ;
  suc m | ih -> ap Nat Nat (\ k -> suc k) (plus m zero) m ih } ;
```

With this definition, $0+n\equiv n$. The claim $n+0=n$ for a variable needs induction. In the successor branch, the induction hypothesis is a path, and `ap` maps it under successor. The negative test checks that a direct reflexivity proof fails.

The implementation divides responsibility among `Unit.positivityReport` in `Resolve.lean`, `checkTargets`, `checkConIndices`, `checkSplit`, `checkSplitI`, and the evaluator's `vapp` and `recBind`. Indexed splits first absorb the indices. On a constructor, the evaluator binds its fields and supplies the recursive results. An ordinary definition cannot use itself by name in resolved source.

## 7. Propositions, sets, equivalences and assumptions

In Unit these are library definitions. A type $P$ is a mere proposition if $\prod_{p,q:P}(p=q)$. A type $A$ is a set if each $x=_A y$ is a mere proposition. Both predicates live at the level of their argument. The classifier $\Omega_i=\sum_{P:U_i}\mathrm{isProp}(P)$ lives one level higher.

This explains two facts about translating Lean. A Lean proof argument may need an explicit path and transport in Unit. Quantification over a large domain may increase the level even if the result is a mere proposition. A proof of `isProp` supplies no rule to resize the proposition.

The library uses bi-invertibility for `isEquiv f`, with section and retraction and their pointwise laws. Path induction defines the canonical function $(A=B)\to(A\simeq B)$. [Axioms.seg](https://github.com/siddhartha-gadgil/unit/blob/e5fb6eb59e44174b782c563942facdcf8565dc4a/core/Axioms.seg) defines univalence as the assertion that this function is an equivalence. A module can take a term of that type as a parameter. There is no special computation rule for the inverse of this function in the checker.

Modules are named contexts. Instantiation supplies arguments for parameters and shares definitions through an environment. A record also supplies a type of instances and projections. This is how one can package mathematical structure without instance search. A successful module check proves a conditional result with its parameters still in scope.

## 8. The integers

The example is built from the actual [crossed-sums proof](https://github.com/siddhartha-gadgil/unit/blob/e5fb6eb59e44174b782c563942facdcf8565dc4a/symmetry/chapters/IntegerQuotient.seg), the [quotient library](https://github.com/siddhartha-gadgil/unit/blob/e5fb6eb59e44174b782c563942facdcf8565dc4a/sag/projective/Quotient.seg) and the [replacement interface](https://github.com/siddhartha-gadgil/unit/blob/e5fb6eb59e44174b782c563942facdcf8565dc4a/sag/replacement/Replacement.seg). The companion reads these files at the pinned revision, builds the required modules in Lean, and passes the resulting source through resolution and checking. This avoids maintaining a second copy of the library proof.

For $u=(a,b)$ and $v=(c,d)$ put $R(u,v)=(a+d=c+b)$. This is proposition-valued since the naturals form a set. Transitivity follows by adding $c+d$, rearranging, and cancelling. Here is the instantiation, omitting the intervening arithmetic proof of transitivity.

```text
pair : U l = Nat * Nat ;
rel (u v : pair) : U l = Id Nat (N.plus u.1 v.2) (N.plus v.1 u.2) ;
module Q = Quotient[l].Quot[pair,rel,\ u v -> N.nat-set _ _,\ u -> refl (N.plus u.1 u.2),\ u v p -> symH p,transitive] ;
```

For metaprogramming, here is a second construction of the relation using Lean constructors for the raw syntax. It uses the unqualified addition in the companion's small example. I ran the generated declaration through resolution and checked agreement with the hand-written relation by reflexivity. A production translator should allocate occurrence numbers systematically.

```lean
def cross (u v : R) : R :=
  .app (.app (.var "plus") (.fst u)) (.snd v)

def generatedRel (occ : Nat) : RUnit :=
  .defn occ "generated" [.vars ["u", "v"] (.var "pair")] (.U (.var "l"))
    (some (.mk (.idT (.var "Nat") (cross (.var "u") (.var "v"))
      (cross (.var "v") (.var "u"))) []))
```

The quotient module maps $u$ to the predicate $x\mapsto R(x,u)$. Equality of two such predicates is equivalent to $R(u,v)$ by function extensionality, propositional univalence and evaluation at $u$. Although the predicate space lies one universe higher, its equalities are small up to equivalence. Replacement gives a small image $Q$, an embedding of $Q$ into the predicate space, and induction on $Q$ into proposition-valued families. The enclosing module assumes univalence and the image and surjectivity parts of replacement. Function extensionality follows from univalence.

To descend a compatible map $f:A\to B$ into a set, associate to each class $q$ the type

$$
\sum_{b:B}\left\|\sum_{a:A}([a]=q)\times(f(a)=b)\right\|.
$$

Compatibility and effectiveness imply uniqueness of $b$, so the displayed type is a proposition. Quotient induction produces an inhabitant, whose first projection defines the descended map. The computation law is a path.

Here is the additional Unit code checked from Lean. Swapping the two components realizes negation. The last example uses definitional computation of the two natural sums inside a propositional equality of quotient elements.

```text
ZDiff : U l = Q.Q ;
mk (a b : Nat) : ZDiff = Q.inc (a,b) ;
sound (u v : pair) : rel u v -> Id ZDiff (Q.inc u) (Q.inc v) = Q.relates u v ;
exact (u v : pair) : Id ZDiff (Q.inc u) (Q.inc v) -> rel u v = Q.effective u v ;
swap (u : pair) : ZDiff = mk u.2 u.1 ;
compatible (u v : pair) (p : rel u v) : Id ZDiff (swap u) (swap v) =
  Q.relates (u.2,u.1) (v.2,v.1)
    (transH (N.plus-comm u.2 v.1) (transH (symH p) (N.plus-comm u.1 v.2))) ;
module Neg = Q.Descend[ZDiff,Q.set,swap,compatible] ;
neg : ZDiff -> ZDiff = Neg.map ;
neg-mk (a b : Nat) : Id ZDiff (neg (mk a b)) (mk b a) = Neg.beta (a,b) ;
one : Nat = suc zero ;
two : Nat = suc one ;
same-difference : Id ZDiff (mk two one) (mk one zero) =
   Q.relates (two,one) (one,zero) (refl two) ;
```

The full repository proof also descends cancellation of simultaneous successors to give an equivalence with the inductive signed representation. This uses `Q.Descend` in one direction and quotient induction for an inverse law. I ran the complete *Symmetry* entry point in addition to the smaller example.

## 9. Where to put the trust boundary for generated code

A value of `List Decl` can be written directly in Lean. Such a value need not be obtainable by resolving Unit source. For example, the following unchecked construction supplies a definition as its own justification.

```lean
#eval checkAll [.defn "circular" "circular" (.pi "A" (.U .zero) (.var "A")) (.var "circular")]
```

Here `checkAll` is the companion wrapper that forces every event from `checkUnits`. It returns success at the internal interface. The equivalent source is rejected by `resolveProgram` with a scope error. This demonstrates a missing precondition if a translator uses the internal API directly. It does not demonstrate acceptance of the circular file by the ordinary driver.

For generated mathematics I recommend the following.

1. Generate `RUnit` values or Unit source. Run `resolveProgram` including its positivity checks. When generating resolved syntax internally, export and resolve the final program afresh.
2. Check every declaration. `checkUnits` returns an extended context even for a bad declaration. The result of each `Event` is a thunk. Force every event, and reject errors, internal failures and overruns. The command-line driver also inspects runtime flags. Avoid selective checking for the final validation.
3. Freeze the intended theorem and the permitted assumptions. Check module parameters, free declarations and universe constraints, including warnings about collapsed contexts. Merely obtaining an exit status of zero cannot ensure that the intended theorem was proved under the intended hypotheses.
4. Use Unit's hidden-argument holes only for the matching implemented by the library. Keep arbitrary LLM proof goals in a separate intermediate representation.
5. For verified translation, define independent inductive judgements for contexts, typing and conversion. State soundness for successful complete checking of resolved programs with well-formed inputs. Also justify runtime shortcuts or replay certificates using a simpler verifier.

The implementation uses explicit fuel and termination arguments. Its logical functions also have some native replacements via `@[implemented_by]`, including pointer comparison, diagnostics, time budgets and counters. A proof about the logical definitions would still require attention to the native execution path. The companion's small `checkAll` illustrates the event interface. For final validation I also exported the integer program and ran the ordinary driver.

## 10. Confirmed correctness defect in level comparison

> **Status: fixed** in commit [`61b56df1`](https://github.com/siddhartha-gadgil/unit/commit/61b56df1), along the lines of the repair proposed below.
>
> - **Iteration bound.** `leastModel` now bounds its rounds by the cap. The bound is $h\cdot(c-\mathit{lo}+1)+1$, where $h$ counts the clause heads and the variables of the starting model, and $\mathit{lo}$ is the smaller of $-1$ and the least starting value.
> - **Exhaustion.** In the unreachable exhaustion branch it returns the current approximation, never `none`.
> - **Direct test.** The test below now gives `false, false, false`, and a genuine loop such as $x+1\le x$ is still detected.
> - **Regression test.** The file case with $k=1001$ is now the failing example `failing/level-large-offset.seg`, which is rejected with a type mismatch.
> - **Test suites.** The regression tests, the failing examples, the *Symmetry* universe tests and the 345-case audit all give the expected results.
> - **Full corpus.** After the fix, the Lean checker was run on all 350 developments in the repository:
>   - which developments: `core`, all 144 `sag` libraries, `sag-model`, `russell-initiality`, `symmetry`, `setzer`, `lazy`, `dilators` and `novikov`;
>   - result: 1,196,857 declarations, 0 failed;
>   - comparison: the output matches the checker before the fix, apart from the timing-dependent list of slow declarations.
>
>   So none of the existing developments relied on the defect.

The original [Level.lean](https://github.com/siddhartha-gadgil/unit/blob/e5fb6eb59e44174b782c563942facdcf8565dc4a/Unit/Level.lean) translates inequalities into Horn clauses on variables with successor offsets. To decide $l\le m$, it propagates lower bounds starting with the atoms in $m$ and asks whether they entail those of $l$. The original [Haskell algorithm](https://github.com/siddhartha-gadgil/unit/blob/e5fb6eb59e44174b782c563942facdcf8565dc4a/src/Level.hs) stops at a fixed point or when a mathematically chosen cap is crossed. The port additionally limits propagation to 100,000 rounds.

The Lean function `leastModel` returns `none` both when a loop is detected and when it runs out of iterations. `leq` takes `none` to mean success. `hasLoop` can also mark an entire consistent context as collapsed. This is a separate limit from the very large `defaultFuel` in the evaluator.

### A small direct Lean test

Assume $x+1\le x\vee y$. Ask whether $z\le x\vee(y+n)$ follows. It fails for every $n$ by taking $x=0,y=1,z=n+2$.

```lean
import Unit.Level
open Unit
namespace LevelCheck
def x := Lvl.var "x"
def y := Lvl.var "y"
def z := Lvl.var "z"
def th := (Theory.empty.addVar "z").addCstr (.le x.suc (x.max y))
def query (n : Nat) := th.leq z (x.max (y.shift n))
-- Both should be false. Take x = 0, y = 1, z = n + 2.
#eval th.loop
#eval query 10
#eval query 100000
end LevelCheck
```

On the original commit the three results are `false, false, true`. The last answer is wrong. Starting from offsets $0$ for $x$ and $n$ for $y$, the clause increases the offset of $x$ by one per round until $n+1$. This is a finite computation.

### Reproducing the error as an ordinary Unit file

`make_case.py` spreads the large offset across a short chain to avoid a deeply nested syntactic level. For a positive integer $k$ it generates 21 level variables and the constraints

$$
x_{i+1}\le x_i,\quad b_{i+1}+k\le b_i\quad(0\le i<9),
\qquad x_0+1\le x_9\vee b_9.
$$

It then asks to put $U_z$ in $U_{x_0\vee(b_0+k)}$. This requires $z+1\le x_0\vee(b_0+k)$. A countermodel has all $x_i=0$, $b_i=1+(9-i)k$ and $z=b_0+k$. The required inequality becomes $z+1\le z$. The original rejects the small control $k=1$ but accepts $k=1001$ with no warning, printing `20 declarations, 0 failed` and `OK`. This establishes a false positive at the ordinary source interface. I did not establish a closed proof of the empty type or find evidence that the supplied mathematical developments trigger the defect.

### Proposed repair

The attached patch uses the existing mathematical cap to compute a sufficient number of iterations. Each non-final iteration raises at least one clause-head coordinate. For well-formed generated inputs its initial value is at least $-1$. No update above the cap continues iteration. With $h$ distinct heads and cap $c$, at most $h(c+1)$ such increases are possible. One further iteration suffices to observe termination. The patch returns the current approximation in the unreachable exhaustion branch, avoiding a false loop report. A verified implementation could prove this branch unreachable or distinguish internal failure explicitly.

This argument removes the arbitrary limit. It assumes the existing cap criterion and the well-formedness of generated models. It does not prove the underlying level algorithm correct. I tested the patch in a separate copy. No repository change was published at the time of this review. The repository has since adopted the repair (see the status note above).

## 11. Checks performed and reproduction

| Check | Original | With proposed patch |
|---|---|---|
| Lean 4.36.0 build | Passed | Passed |
| Repository regression output, including 23 examples, read-back and 4 domain developments | Matched | Matched |
| 45 expected-failure examples including diagnostics and exit codes | Matched | Matched |
| Generated repository audit | 345 of 345 matched | 345 of 345 matched |
| *Symmetry* entry points | 11,714, 2,215 and 1,270 declarations passed | Same |
| *Symmetry* universe tests | Expected 12 acceptances and 12 rejections | Same |
| Companion, including exported integer program | Passed | Passed |
| Invalid large level judgement | Incorrectly accepted | Correctly rejected |

The counts for separate developments include shared imports. I did not run every mathematical development or rebuild the Haskell checker. The comparisons use the repository's expected outputs, source inspection, explicit countermodels and actual Lean executions. Total Lean definitions and passing tests establish neither general soundness nor equivalence to the Haskell implementation.

From the repository root, set `D` to the absolute path of the extracted companion directory. The integer example reads the repository sources at the indicated revision. Its symlinks must resolve.

```sh
lake build
lake env lean --run "$D/Foundations.lean" /tmp/Differences.seg
SEG="$PWD/.lake/build/bin/seg"
(cd /tmp && "$SEG" Differences.seg)
lake env lean "$D/LevelCheck.lean"
python3 "$D/make_case.py" > /tmp/LevelCase.seg
(cd /tmp && "$SEG" LevelCase.seg --budget 120)
```

The printed negative results in the companion are intentional. The final command should return a type error after the fix. To try the patch in a clean copy of the pinned checkout, use `git apply "$D/level-fix.patch"`, rebuild, and repeat. Then run

```sh
./run-tests-lean.sh | diff tests.expected -
bash failing/run.sh | diff failing/expected -
UNIT_CHECKER="$PWD/.lake/build/bin/seg" python3 symmetry/check.py --universe-tests
python3 tests/audit/run.py --checker "$PWD/.lake/build/bin/seg" --out /tmp/unit-check-report
```

For a Lean-to-Unit translator, the most useful next theorem would connect a complete successful validation to an independent judgement of well-formed programs, including scope, positivity, conversion and universe assumptions. Statement fidelity is a further obligation. A checker can validate a perfectly well-typed translation of the wrong statement.
