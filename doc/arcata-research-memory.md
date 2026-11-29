# Arcata and constructive algebraic geometry in Unit

Research memory, 7 November 2026. Thierry asked how much of Deligne's Arcata lectures could be represented in Unit, especially in SAG, while another terminal develops gerbes and H² following Deligne's *Le symbole modéré*, §§5.3–5.5. The discussion connected proper base change to the Unit proofs of ZMT, examined constructive obstacles, and proposed systematic arithmetic triangular algebra in the spirit of Kronecker, Ritt, Wu, and Yengui. The immediate priority became an internal proof that étale algebras are locally standard étale.

The implementation plan is in [the standard étale handoff](etale-standard-product-handoff.txt). This memory records the broader mathematical direction. Source status below reflects inspection of existing proofs and their recorded checks; no proof code was changed or checker run for this discussion.

## Arcata and the cohomological layer

Sources are [arcata.pdf](../../arcata.pdf) and [deligne1.pdf](../../deligne1.pdf). Arcata is Deligne's introductory account of étale cohomology, written up by Boutot; the local PDF is the English translation. Deligne §§5.3–5.5 discuss gerbes interpreting H², the torsor action, and extensions involving the Picard stack of torsors.

Much of Arcata I–II and the Brauer material in III.1 has natural counterparts in the existing torsor, Eilenberg–Mac Lane, and higher-type developments. Useful concrete applications of the gerbe work would be:

- root gerbes of line bundles and the Kummer obstruction, in the appropriate topology and with the required invertibility hypotheses;
- the gerbe of lifts of a PGL torsor to a GL torsor, and its relation to the Brauer obstruction;
- comparison of the geometric descriptions with the existing H¹/H² interfaces.

Do not identify an internal type K(A,n) with the corresponding étale sheaf object without the sheaf/descent argument. Likewise, root-topology results do not automatically establish the corresponding assertions for the étale topology. The other terminal's gerbe work supplies the language for these applications; its latest endpoint should be read before assigning more work.

Higher direct images, constructibility, geometric results on curves, proper base change, local acyclicity, and duality require substantial additional geometry. Encoding gerbes does not itself discharge these geometric inputs.

## Where ZMT enters proper base change

Arcata IV.2.1 reduces degree-zero proper base change to lifting clopen subsets, equivalently idempotents in global sections. Its proof uses finiteness of global sections, formal comparison, and henselianity.

Arcata IV.2.2 identifies finite étale covers of a proper scheme over a noetherian henselian local base with those of its closed fibre. Full faithfulness is reduced to clopen graphs. Essential surjectivity proceeds through nilpotent invariance, a compatible formal cover, Grothendieck existence, and Artin approximation after reduction to a henselization of a finite-type Z-algebra. A formal cover is not already an algebraic cover.

The most direct connection to Unit ZMT is Arcata IV.4.1. To lift a divisor on a curve fibre, it isolates a quasi-finite subscheme near its support and uses a henselian decomposition into a finite part and a part missing the closed fibre. This is a natural application of finite-fibre ZMT plus idempotent lifting. IV.4.2 offers a separate formal-existence/approximation proof of the Picard lifting statement.

The current ZMT work also constructs finite correction arguments for approximate sections. The Peskine two-chart proof provides a particularly concrete example: finite free monic chart algebras, finite module presentations, finite Laurent windows, and correction by coded Noetherian dependence. These are relevant techniques for finite determination, but they are not yet general formal functions, Grothendieck existence, or Artin approximation.

Relevant developments:

- [zmt-general](../sag/zmt-general/README.txt): arbitrary-base, all-dimensional finite-fibre ZMT;
- [zmt-peskine-two-chart](../sag/zmt-peskine-two-chart/README.txt): the second completed ZMT proof, using two charts and finite correction;
- [zmt-descent](../sag/zmt-descent/README.txt): universal finite coefficient data and specialization;
- [zmt-formal-projector](../sag/zmt-formal-projector/README.txt): distinctions between formal projectors and algebraic approximation;
- [filtered-cohomology](../sag/filtered-cohomology/README.txt): the precise scope of available finite-control statements.

## Constructive assessment

The henselian finite-part lemma appears accessible by explicit algebra. Start with a ZMT finite subalgebra B, an element s congruent to 1 modulo IE, and B_s ≅ E_s. On the special fibre, finiteness of the localization gives a polynomial relation for 1/s and hence a residual idempotent isolating that localization. Henselian idempotent lifting then isolates a finite factor. This is a proof direction, not a newly checked Unit theorem; specify the henselian-pair and finiteness hypotheses before implementation.

For the original ZMT element there is a useful sharper identity. Clearing denominators in a finite witness for s−1 ∈ IE gives s^N(s−1) ∈ IB, for N≥1. In B/IB, e=s̄^N is idempotent, s̄e=e, and (B/IB)e ≅ (B/IB)[1/s̄] ≅ E/IE. This uses the actual finite image subalgebra; it does not assume B/IB → E/IE is injective. After refining s to select a further residual factor, s≡1 modulo IE need not remain true.

Further constructive work includes finite-support replacements for arguments choosing closed points, divisor representations, and effective algebraization. Nilpotent lifting of rigidified étale objects should exploit uniqueness or contractibility, rather than introduce countable choice to select a tower of representatives. Such uniqueness does not prove effectivity of the resulting formal object.

## Kronecker and arithmetic triangular algebra

Thierry recalled Kronecker's work on extensions of Z[X₁,…,Xₙ] and Wu's reconstruction of algebraic geometry using Ritt's methods. The proposed common language is finite presentations together with monic triangular towers, localization witnesses, further quotient relations, and explicit specialization identities.

Two existing Unit constructions already fit this direction:

1. Universal coefficient descent works over A₀=Z[C₁,…,Cₘ] with a map A₀→R. The map is not assumed injective or surjective; this is not a transcendence-basis construction for R.
2. The two-chart ZMT proof maps finite free monic algebras onto the chart algebras and retains the extra equations as explicit module relations. Its current independent monic polynomials over the base suggest the generalization to towers whose coefficients depend on earlier roots.

For Sᵢ=Sᵢ₋₁[Yᵢ]/(Pᵢ), with Pᵢ monic of degree dᵢ, bounded monomials give an explicit finite free basis. This supports multiplication matrices, determinants, norms, and finite module presentations without a field or factorization hypothesis. These bases and identities survive arbitrary base change.

[PseudoDivision.seg](../sag/perdry/PseudoDivision.seg) already proves arbitrary-ring pseudodivision with an explicit identity a^m p=fq+r and a remainder bound. Iterating this suggests a certificate calculus for triangular reduction. For nonmonic equations every inverted initial must be recorded.

Three distinctions must remain explicit:

- Over Z[Y]/(2Y), inverting 2 leaves Y=0, whereas reduction modulo 2 leaves a free variable. Generic calculations over Q or rational-function fields discard essential fibres.
- Field-valued zeros cannot distinguish k[x]/(x²) from k[x]/(x). Retain ideals, multiplicities, and module relations for deformation arguments.
- Algorithmic results over discrete fields do not automatically provide intuitionistic constructions over arbitrary rings. Factorization, degree decisions, and prime selection need their stated hypotheses.

A useful exact algebraic lemma is: if I:h^N=I:h^(N+1), with N≥1, the colon chain has stabilized and

    I = (I:h^∞) ∩ (I+(h^N)).

For f=i+h^N g in the intersection, h^N f∈I implies h^(2N)g∈I; stabilization gives h^N g∈I. This retains nilpotents, unlike replacing the exceptional part by a radical. Computing stabilization and arranging termination of an arithmetic triangular procedure remain proof obligations. Saturation and intersections do not automatically commute with arbitrary specialization; this identity is not a substitute for a base-change theorem.

No complete general arithmetic Wu theorem was established or located in this discussion. The proposed synthesis uses triangular structure where useful and Gröbner/coherence calculations for ideal membership, syzygies, and saturation. It need not wait for irreducible decomposition.

## The immediate standard étale problem

The intended result is an actual finite principal cover, with Σ cᵢhᵢ=1 and algebra isomorphisms E[1/hᵢ] ≅ (R[T]/Pᵢ)[1/(GᵢPᵢ′)], Pᵢ monic. The current generic hit-or-split cover theorem is already internal to Unit. Its remaining local input should come from finite algebraic certificates, not an invocation of a meta-level conservativity argument.

The proposed new experiment is to generalize the prime-free field product theorem to a ring k with merely (a=0 or a unit) for each scalar, allowing k=0. A zero base makes the target algebra zero, represented by the monic polynomial 1. This success case may let finite field calculations avoid a nontriviality assumption. The generalization is unproved; intermediate minimality and distinctness arguments need an audit, not just deletion of the hypothesis.

After obtaining a finite product of separable monogenic algebras, select a component by scanning its idempotents relative to the current ideal. Their sum is 1; if all belong to the ideal, obtain the split exit. This can avoid a selected prime during the field calculation.

Correction discovered while designing the handoff: the current unrefined `Fields` parameter requires a single generator on every original ZMT output. This is too strong: take E=F₂³ and s=1. Every element satisfies T²−T, so no element generates E. The new interface must permit a selected-component refinement before requesting `Factor`, or return the final chart data directly. This is a mathematical requirement, not merely an implementation convenience.

For the same reason, a triangular tower does not by itself give a standard étale presentation. F₂→F₂²→F₂⁴ is a tower of monic standard étale extensions whose composite has no single generator. The endpoint must allow finite covers or products.

The handoff also identifies the existing smoothness-based `ShortLocalEtale.theorem`. The local monogenic data are built before flatness is used; extend the descent/assembly through that smooth endpoint to target formal étaleness directly, rather than silently assume general étale flatness.

## References for continuation

- [Wu, Basic principles of mechanical theorem proving in elementary geometries](https://link.springer.com/article/10.1007/BF02328447), 1986. The abstract explicitly identifies the Ritt-based constructive theory of varieties; the full article was not available in the inspection.
- [Aubry, Lazard and Moreno Maza, On the Theories of Triangular Sets](https://www.csd.uwo.ca/~mmorenom/Publications/Aubry-Lazard-MorenoMaza-1999-JSC.pdf), 1999. Relationships between characteristic sets, regular chains, saturated ideals, and towers of extensions.
- [Yengui, A dynamical solution of Kronecker's problem](https://drops.dagstuhl.de/entities/document/10.4230/DagSemProc.05021.3), 2006. Ideal membership over Z[variables] by dynamical Gröbner bases over principal domains.
- [Hadj Kacem and Yengui, Dynamical Gröbner bases over Dedekind rings](https://doi.org/10.1016/j.jalgebra.2010.04.014), 2010. Includes zero divisors and syzygies.
- [Lombardi, Neuwirth and Yengui, Generalised Buchberger and Schreyer algorithms for strongly discrete coherent rings](https://arxiv.org/abs/2411.16460), 2024. Constructive algorithms with explicit termination hypotheses.
- [Stacks, Local structure of étale ring maps](https://stacks.math.columbia.edu/tag/0G1A). Classical comparison and the failure of closure of standard étale maps under composition; not a constructive Unit proof.
