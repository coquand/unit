Arens-Kaplansky 1948 (ak1.pdf), pointfree: rings with a^4 = a and a^3 = a
==========================================================================

Note: unit/doc/arens-kaplansky-a4.tex.  Check from unit/:

    ./segc sag/arens-kaplansky all

Only Ring.seg (linked to sag/pn) is used; no Theory parameters, no postulate.

TwistedProduct   the product a * b = a b + (u a)(u b) for an additive u with
                 u 1 = 0, u((u a)(u b)) = 0, u(ab) = a(u b) + (u a)b + (u a)(u b):
                 a commutative ring (associativity via five monomials).
A4Boolean        Theorem 3.1 (1): A commutative with a^4 = a  =>  (A, +, *) with
                 u a = a + a^2 is a Boolean ring, squaring is an involutive
                 automorphism of it, and a b = a * b + (u a) * (u b).
BooleanA4        Theorem 3.1 (2): a Boolean ring E with an involution s, with
                 v a = a + s a, gives (E, +, .) commutative with a^4 = a, a . a = s a.
Rng              rings with 1 not assumed commutative (record Rng), the opposite
                 ring, and: idempotents of a reduced ring are central.
A4Commutative    Lemma 2.1: a ring (Rng) with a^4 = a is commutative; it then
                 feeds A4Boolean (Comm.boolean).
A3               Lemma 5.1 and Theorem 5.2: a ring with a^3 = a is commutative;
                 eps = 3, eta = 4 split it; eps A is Boolean; every b in eta A is
                 uniquely e1 - e2, e1 = -(b^2 + b), e2 = -(b^2 - b) orthogonal
                 idempotents.
RoundTrip        the two constructions are inverse (on products and squaring).
F4Structure      Definition 4.1 and Theorem 4.2: an F4-structure x on
                 N = {a + a^2} (x(f b) = f x(b), x(b)^2 + x(b) = b) is additive,
                 and Phi(alpha, beta) = alpha + x beta, Psi a = (a + x(a + a^2), a + a^2)
                 are inverse, Phi additive and multiplicative for F + N omega.

Not yet formalised: the statement on morphisms in Theorem 3.1; Theorem 4.3 (the
countable recursion: x(beta) = beta sum_{k<=n} a_k g_k is defined from
the mere existence of n, so it needs unique choice, i.e. the Theory segment
with truncations).
