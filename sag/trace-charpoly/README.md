# sag/trace-charpoly

Answer to a question of Claude Quitté: for an endomorphism u of a finitely
generated projective module over a commutative ring A, Tr(u) is a polynomial
with integer coefficients in the coefficients of the characteristic
polynomial C_u(X) = det(X Id_M - u) (Lombardi–Quitté, ch. V §8).

## Statement

M = Im P with P in M_n(A) idempotent, Q = I - P; u is given by a matrix U with
U P = U (U vanishes on Im Q; the hypothesis P U = U is not needed). Then
C_u(X) = det(X P + Q - U) = sum_{k <= n} c_k X^k, Tr(u) = tr U, and

    tr U = - sum_{r=1}^{n} c_{r-1} c_r prod_{j=r+1}^{n} (1 - c_j).

Declaration: `ProjectiveTrace.Over[A,setA,n,P,idem,Phi,UP].theorem`
(the matrix U is the parameter `Phi`, since `U` is a keyword), of type

    Id R (CT.DD.trace n Phi) (neg (TF.tailsum n zero))

where
- `idem : (k i) -> mmul n P P k i = P k i`, `UP : (k i) -> mmul n Phi P k i = Phi k i`
  (`DT.mmul n X Y` is the matrix product X Y, matrices given by columns);
- `CT.DD.trace n Phi = sum_j Phi j j`;
- `TF = TraceFormula.Formula[A, c]` with `c k = CP.coef characteristic k`,
  `characteristic = det pencil`, `pencil j i = X P_ji + ((I - P)_ji - Phi_ji)`;
- `TF.tailsum m k = sum_{r=k+1}^{k+m} c_{r-1} c_r prod_{j=r+1}^{k+m} (1 - c_j)`
  (defined by recursion on m, with `TF.prodFrom`), so `tailsum n 0` is the sum above.

## Proof (files)

- `DualDeterminant`: over the dual numbers A[eps] (QuadraticPairs with a = 0),
  det(I + eps N) = 1 + eps tr N, by induction on n in the exterior model
  (elements with coordinates in eps A multiply to 0).
- `CharTrace`: the X^(n-1)-coefficient of chi_a = det(X I - a) is - tr a.
  ExteriorRelation applied to the relation "degree <= k, X^k- and
  X^(k-1)-coefficients (w0, w1)" from A[X] to A[eps] gives
  chi_a ~ det(I - eps a).
- `TraceFormula`: pure algebra. If e_0 + .. + e_n = 1 and, for s <= n,
  e_s c_s = e_s, e_s c_j = 0 (j > s), e_s c_(s-1) = - e_s t (c_(-1) = 0),
  then t = - tailsum n 0 (no orthogonality needed).
- `ProjectiveTrace`: (X P + Q - U)(X Q + P) = X I - U and (X P + Q)(X Q + P) = X I,
  so C R_Q = chi_U and R_P R_Q = X^n, hence C X^n = R_P chi_U; with
  e_s R_P = e_s X^s (RankPolynomial, e_s = r_s the coefficients of the rank
  polynomial) the coefficients of e_s X^n C = e_s X^s chi_U and of its product
  by X give the three hypotheses of TraceFormula with t = tr U; sum e_s = 1 is
  RankPolynomial.total.

The other .seg files are relative links to ../grothendieck-idempotents (which
links further to ../etale-direct and ../etale-local).

## Check

    ./segc sag/trace-charpoly all      (from unit/; about 3 s, the new files 0.3 s)

## Assumptions

No new axioms; the Theory parameters are those of sag/grothendieck-idempotents
(univalence `univ`, replacement `images`, `surjections`; funext is derived).
