# galois/: Galois descent for modules, by univalence

Check from the `unit` root: `./segc sag/galois all`. Cold run: 25 modules, 0 failed, 0.26 s.

Theory parameters: univalence and replacement (`images`, `surjections`).
Function extensionality is derived from univalence. No new axioms.

## Statement

A group action is a family over a classifying type. The data are:

- `B : U l`, a type with a point `pt` that is merely connected to every point;
- `e : Fin n ~ (pt = pt)`, so that B is BG for the finite group G = (pt = pt);
- `L : B -> CRing`, a family of rings. Its fibre `L pt` carries the action of G by transport.

The ring of invariants is the ring of sections, `K = (z : B) -> L z`, with pointwise operations.

The Galois data in `L pt` are elements x_1..x_m, y_1..y_m and c such that:

    sum_i x_i h(y_i) = 1 if h = refl, and 0 otherwise    (Chase-Harrison-Rosenberg)
    sum_k g_k(c) = 1                                     (the trace is onto)

**Theorem** (`Descent.Over.Galois.descent`). The map that takes sections,

    Psi : ((z : B) -> Mod (L z)) -> Mod K,    N |-> (z : B) -> N z,

is an equivalence of types. Its inverse sends M to the family z |-> Hom_K(L z, M).

The theorem identifies Mod(L^hG) with Mod(L)^hG. No descent datum, cocycle condition or coherence is ever written down. A family of L z-modules over B already *is* an L pt-module with a semilinear G-action, and its coherences are those of the identity types of B.

## Proof

| step | file, declaration |
|---|---|
| A family of propositions holding at pt holds everywhere; a section of a family of sets is determined by its value at pt; a G-invariant element extends to a section (by J, the invariance at refl is all that is needed) | `Sections`: `elim`, `Family.ext`, `Family.Extend` |
| sum_{n+1} f = f j + sum_n (f . skip j); an injective map Fin n -> Fin n preserves sums; delta lemma | `FinSums`: `pull`, `reindex`, `delta` |
| A0 u = sum_k g_k u is invariant, and A0 (h u) = A0 u (reindexing by right and left multiplication); the averaging map `avg z : N z -> sections` at every z; additive and K-linear | `Averaging`: `A0-inv`, `A0-left`, `avg`, `avg-add`, `avg-sm` |
| Hom_K(L z, M) is an L z-module | `Coinduced.At.Coind` |
| sum_i x_i A0(y_i u) = u; with N = L this gives a = sum_i T(a y_i) x_i | `Descent`: `Recover.recover`, `dual` |
| Psi (Phi M) = M: beta s = s(pt)(c), alpha u = (a |-> T(a) u) | `Descent.Down.same` |
| Phi (Psi N) = N: eps u = (a |-> avg(a u)) is an equivalence (a proposition, so it is checked at pt), with left inverse f |-> sum x_i f(y_i)(pt) and right inverse f |-> sum y_i f(x_i)(pt) | `Descent.Up.same` |

Univalence enters the proof in two places:

- **The structure identity principle for modules** (`ModuleSIP.sip`). It turns the linear bijections into equalities in `Mod K` and in `Mod (L z)`.
- **The fact that being an equivalence is a proposition** (`EquivProp`). This is what lets the inverse be checked at pt only.

## Galois data from a separated element (speiser5.pdf)

`PrimitiveElement.seg`, theorem `Over.At.descent`. Take x in L pt whose conjugates are separated from it: Q(x) = prod_{g /= 1} (x - g x) is a unit. Then descent holds with no other hypothesis on L, and in particular without L = K[x]. The data are those of speiser5's footnote, where the idempotent is e(x, y) = Q(y)/P'(x):

    Q(Y) = prod_{g /= 1} (Y - g x) = sum_i q_i Y^i,   x_i = q_i / Q(x),   y_i = x^i,   c = x_0.

- The delta condition holds because Q(h x) has the factor (h x - h x) when h /= refl.
- The trace of c is 1 (Euler's formula). Transporting the delta condition gives M N = 1, with M_hi = g_h(x_i) and N the Vandermonde matrix (g_k x)^i. Hence N M = 1, and its (0,0) entry is sum_k g_k(x_0) = 1.
- N M = 1 follows from: a polynomial with n coefficients that vanishes at n points with unit differences is 0 (`Vandermonde.vanish`, by synthetic division). No determinants are used.

`Vandermonde.seg` (generic ring) contains Horner evaluation, synthetic division (`div-eq`, `recover`), `vanish`, `Square.nm` (M N = 1 implies N M = 1 for a Vandermonde N), and the coefficients of a product of linear factors (`poly`, `ev-poly`).

## Speiser 1919: H^1(G, GL_r(L)) = 1 (speiser4.pdf, speiser5.pdf)

`Speiser.seg`. Assume Galois data, and that L pt is a discrete field: every element is 0 or a unit, and 1 /= 0. Then:

- `Form.trivial`: if N is a family of L z-modules with N pt ~ L^r, then N is the constant family z |-> (L z)^r.
- `speiser`: the same statement with the isomorphism given only merely.
- `connected`: the type `Forms r = (N : Fam) * || N pt ~ L^r ||`, pointed at the trivial form (`base`), is connected. Any two forms are merely equal, which is H^1 = 1.

The proof follows speiser5's Lemma 1.0.1:

1. The finitely many sections F_kj = avg(x_k f(e_j)) span N pt over L. This comes from `Descent.recover` and `dual`, together with the K-linearity of averaging.
2. `Selection.select` (Gaussian elimination over a discrete field) picks r of them whose values at pt form a basis.
3. The map Theta_z(b) = sum_i b_i S_i(z) is an equivalence at pt, hence at every z, so the two families are equal.

The cocycle alpha of the notes is the transport of N. It is never written down.

`Selection.seg`: let v_1..v_N span R^n over a discrete field. Then n of them form a basis: they span, and they are independent. The proof is by induction on n, with a pivot on the first coordinate. `FinSums` has the flattening Fin m x Fin r -> Fin (m r) (`flat`, `sum-flat`).

## Instance: the split quadratic extension

`SplitQuadratic.seg`:

- B is the type of types merely equal to Bool. Its loop space is computed by univalence: (pt = pt) ~ (Bool = Bool) ~ Aut(Bool) ~ Fin 2.
- L(X) = R^X, and transport along `ua phi` is precomposition with phi^-1, by induction on equivalences.
- The Galois data are x = y = (delta_true, delta_false) and c = delta_true.
- `Over.descent` gives Mod K ~ ((z : B) -> Mod (R^z.1)).
- `Over.invariants` gives K ~ R: an invariant section is constant.

## Not done

- The general bridge: from a finite group acting on a ring by automorphisms, build B = BG (G-torsors) and L.
- Deriving c from an arbitrary x, y condition, for non-square data. For data coming from a separated element this is done (`PrimitiveElement`).
