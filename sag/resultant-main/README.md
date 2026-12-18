# resultant-main/: [QT] XI.1.1 for the generic system (assembly)

Reference [QT]: C. Quitté, C. Tête, *Une approche combinatoire pour le
fondement du résultant multivarié* (arXiv:2308.12232); line numbers are
those of the pdftotext file m.txt.  XI.1.1 at 25892, the injectivity of
x X_1 on B'_d at 25956-25963, VII.1.3 at 17689, II.4.1 at 4999, II.2.3 at
4805, II.1.4 in `../resultant-regular`.

Check: `./segc sag/resultant-main all` from the `unit` root (250 modules,
0 failed, about 8 s; the owned module `GenericInj` takes 0.2 s).

Assumptions: the Theory parameters of `All.seg`, the same as the linked
directories: function extensionality `fe`, univalence for propositions
`propUA`, replacement (`images`, `surjections`).  No new axioms, no
univalence.  Library files are relative links (read-only) to the files of
`../resultant-degree`, `../resultant-saturation` and `../resultant-bezout`
(and, as in those directories, `../cffr`, `../resultant-strand`,
`../resultant-standard`, `../resultant-graded`, `../resultant-regular`,
`../macrae`, `../wiebe`).  The two files named `Saturation.seg` are both
needed: `Saturation.seg` is resultant-bezout's (II.4.1), and
resultant-saturation's (VII.1.3) is linked as `SaturationGeneric.seg` (a
file-module takes the name of its link; the file does not name itself).
resultant-bezout's `Resultant.seg` is not used and not linked.  Owned file:
`GenericInj`.

## Setting and conventions

k any commutative ring, n = T + 1 variables, the generic system of n forms
of degrees c_i + 1: `Generic.Over[k,n,i |-> c_i + 1]` (A = k[a] = `G.CR`,
P = `G.av`).  The conventions of the four directories agree with no
transport of coefficients: resultant-regular's d_i is c_i + 1, which is
`Count.Forms.D` = `DegreeStep.Over.D` and Bezout's `b`; n = T + 1 is
DegreeStep's and the strand's; the coefficient vector of P_i is indexed by
the monomials of degree c_i + 1 in the order of `Monomials.dec` in all of
them (`Bridge.Over.form`); <P> of resultant-saturation is resultant-graded's
`Bridge.Over.InP` (`Localised.Over.in-InP`, by `refl`), and Bezout's
`Format.InP` is the same membership; A[X] is the same ring.  delta of
Bezout and of the strand are both `Count.delta-deg n c`; d = a + delta + 1
is `suc (plus a delta)` in DegreeStep and `plus delta (suc a)` in Bezout
(`dd-eq`).  The only index transport needed is for the variable X_i, which
has three names, identified by named lemmas:

| name | where | lemma |
|---|---|---|
| `G.Xv i` = `varAt` (the tower's variable) | resultant-regular, resultant-saturation | `GenericInj.Over.xv-agree` (= the monomial) |
| `SB.Xv i` = X^(e_i), e_i = `GenericIndex.unitE i 1` | resultant-bezout | |
| the form of degree 1 with coefficients `DegreeStep.Over.Xi i` (e_i = `DegreeStep.unit-exp`) | resultant-degree | `GenericInj.Over.form-mono`, `form-var`; `GenericInj.unit-exp-eq`, `zero-exp-eq` |

## Results

| [QT] | statement | declaration |
|---|---|---|
| II.2.3 | resultant-saturation's <P>^sat (`SaturationGeneric.Over.Sat`, truncated) and resultant-bezout's (`Saturation.Over.Sat`) are the same set | `GenericInj.Over.sat-to`, `sat-from` |
| (XI.1.1 proof) | an element of A[X]_d (coefficients y) is homogeneous of degree d | `GenericInj.Over.hom-iota0` |
| VII.1.3 ii + II.4.1 ii, as used in XI.1.1 (m.txt 25956) | generic system, every i, every d = a + delta + 1: F in A[X]_d and X_i F in <P>_(d+1) give F in <P>_d, i.e. `DegreeStep.Over.Form.Inj a` for l = X_i | **`GenericInj.Over.inj`** (proof `Inj.result`) |
| XI.1.1, one step | generic system, XI.1.3 in degree d: R(B_d) = R(B_(d+1)) up to a unit | `GenericInj.Over.Independence.step` |
| XI.1.1 (ideals, d >= delta + 1) | generic system, l = X_i, XI.1.3 in every degree: R(B_d) = R(B_d') up to a unit, for all d, d' >= delta + 1 | **`GenericInj.Over.Independence.result`** |

Proof of `inj` (the book's, m.txt 25956): (1) X_i F in <P> in A[X]
(`Bridge.Over.fwd` and `ByForm.iota-times`: iota(X_i y) = iota(y) X_i;
`in-XF`); (2) F in <P>^sat (`SaturationGeneric.Over.sat`, VII.1.3 ii);
(3) F in <P> (`Saturation.Over.sat-above`, II.4.1 ii, with P regular by
`Generic.Over.generic`, II.1.4; `in-F`); (4) y = kappa(iota y) is in the
image of S_d (`Bridge.Over.back`).  Then `Independence` is
`DegreeStep.Over.Reg[generic].Variable[i, inj i, gr]`.
`R(B_d)` is `DegreeStep.Over.Reg.RB a` (d = a + delta + 1), the MacRae
invariant; "=" is `StrongGcd.Associated` (equal up to a unit).

## Hypotheses still standing

- `DegreeStep.Over.Form.XI13 a` for l = X_i, in every degree d = a + delta + 1
  ([QT] XI.1.3): Gr F_0(G_(d+1)) >= 2 for G_(d+1) = A[X]_(d+1)/<X_i, P>_(d+1).
  The book proves it for systems covering the system Q of XI.1.3 (e.g.
  the generic one) from XI.1.4 iii and I.7.1.

`Form.Inj` and the regularity of P (`Bridge.BookReg`) are discharged for
the generic system.

## Gaps

- XI.1.3 / XI.1.4 (the hypothesis above).
- The case d = delta (B'_delta = A[X]_delta / <P, nabla>_delta), and the
  equality of the normalised generators R_d (not only of the ideals R(B_d)):
  as in `../resultant-degree`.
- Only the generic system (VII.1.3 is proved only there); for a
  specialisation of it, XI.1.1 is not derived.

## Notes on the text

none
