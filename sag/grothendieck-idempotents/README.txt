sag/grothendieck-idempotents: the algebra of idempotents of Grothendieck
(ACMC3, Theorems III-11.5 and III-11.6; Lombardi-Quitte, 3rd edition draft).
Note: unit/doc/acmc3-algebre-idempotents.tex (style ACMC3).

Check:  ../../segc sag/grothendieck-idempotents all   (from unit/; about 2 s)
No new axioms; rests on the univalence and replacement parameters of
Theory (funext).  Library files are links to ../etale-direct.

Setting.  k any commutative ring, B free of rank n with structure
constants c (c i j m = coordinate on eps_m of eps_i eps_j), commutative
and associative.  For a k-algebra A, A (x) B is A^n with the product
BasisProduct.prod; mat u is the matrix of multiplication by u.

Theorem 11.5 (IdempotentAlgebra.Over.Presented, E any algebra presented
by f_m = (G^2 - G)_m, G = sum X_i eps_i):
  1b  matrix-idempotent   L(x) = mat x is an idempotent matrix
  2   represents A        Hom(E, A) = idempotents of A (x) B,
                          phi |-> (phi x_i)_i  (represents-value)
  3   jacobian-reflection the Jacobian is 2 L(x) - I  (entry (j,i) = df_i/dX_j)
      det-square, newton  (det J)^2 = 1, so det J is a unit: E is Newton
  1a  is the definition of mat; 1c (the rank polynomial) is not formalised.

Theorem 11.6 (Separable.Over.Represent.theorem), with a = 1_B and d a
two-sided inverse of the trace Gram matrix (Disc_{B/k} invertible):
  Hom_k(B, A) = rank-one idempotents of A (x) B,   h |-> (h eps'_i)_i,
where "rank one" (RankOne.Over.RankOne) means: idempotent, tr(mat u) = 1,
and all 2 x 2 minors of mat u vanish.  This replaces E[1/r_1] of ACMC by
E / <1 - tr L(x), minors of L(x)>; the rank polynomial is not needed.
Main steps: RankOne (w u = tr(w u) u, so b |-> tr((1 (x) b) u) is an
algebra map), Separable.key (tr((1 (x) b) u0) = b for the separability
idempotent u0 = (eps'_i)_i), Separable.absorb ((1 (x) b) u0 = b u0).
Not formalised: that this rank-one quotient of E is a Newton algebra.

Files: BasisProduct, Reflection (2K - I squares to I), IdempotentAlgebra,
RankOne, Separable.
