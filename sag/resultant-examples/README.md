# resultant-examples/: computations by evaluation

`Examples.seg` (every statement proved by `refl`), over the resultant-strand
library (all files linked) plus `ZInt`, `ZRing` (artin-rees / acl-zmt) for Z.
Check: `./segc sag/resultant-examples all` from the `unit` root.

- counts: N 3 4 = 15; three quadrics: delta = 3, chi_3 = 1, chi_4 = 0,
  dim K_(.,4) = 3 -> 18 -> 15, r_0 = 15, r_1 = 3; format (2,3): 5 x 5 Sylvester in degree 4;
- over Z, P1 = X^2 + 2XY + 3Y^2, P2 = 5X^2 + 7Y^2: the 16 entries of S_3 and
  its maximal minor 204 = Res(P1, P2) (Examples.res-204, about 1 s).
