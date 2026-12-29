# Guide to the proof
<!-- version 1.00 - Describe the definitions, the three proofs and the checks. -->

Read the [definitions](NullSections/Defs.lean) and the [comparison file](RegistryChallenge.lean) first. The comparison file has about 130 lines and contains everything that the main theorems say.

The comments above the compared theorems name all hypotheses. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

A section `K ∩ (x + V)` is called null if its `j`-dimensional Hausdorff measure is zero.

## Coordinates

Almost every `k`-plane in `ℝ^(m+k)` is the graph `V_A = {(u, Au)}` of an `m × k` matrix `A`. The map `P_A(u, v) = v - Au` has kernel `V_A` and takes the place of the orthogonal projection onto the complement of `V`. After a permutation of the coordinates every plane is the graph of a matrix with entries in `[-1, 1]`. [Coord](NullSections/Coord.lean) and [GrDim](NullSections/GrDim.lean) show that this chart changes distances by bounded factors only, and Coord shows that null sections correspond. So dimensions and null sets of planes can be read off from matrices. In these coordinates all spaces carry the supremum norm.

An intermediate space `W` of dimension `m + j` between `V^⊥` and `ℝ^(m+k)` becomes a second matrix `D` with the projection `T_D`, and `P_A = P_X ∘ T_D` when `A` is `glue X D` ([Core](NullSections/Core.lean)).

## The common part

1. [Borel](NullSections/Borel.lean): the relation between points and null sections is Borel. [Select](NullSections/Select.lean): if many sets of points on null sections are large, there is a measurable family of measures with a ball bound that are concentrated on them, the test measures.
2. [Flag](NullSections/Flag.lean): a null section projects to a set of zero volume in the direction of the plane.
3. [Slice](NullSections/Slice.lean): the slicing estimate of Hong, Liang and Shen. Let `0 ≤ θ' < θ < j`. A measure on the matrices `A` with ball exponent `mk - θ'` gives, for almost every `D`, a measure on the matrices `X`. It is carried by countably many sets, and its restriction to each of them has ball exponent `mj - θ`. [SliceGood](NullSections/SliceGood.lean) restricts to one of these sets.
4. [Translate](NullSections/Translate.lean): the argument of Section 3 of the paper, also for singular measures on the matrices. If the test measures give small mass to boxes, they are zero.

## Theorem 1.5, and Theorem 1.2 for `j ≥ m`

1. [Reduce](NullSections/Reduce.lean): the projection along a random subspace of the plane reduces to `k ≤ m + j + 1`.
2. [Zero](NullSections/Zero.lean): Lemmas 4.1 and 5.3. The Gaussian pairings of a fixed measure with measures on null sections tend to zero.
3. [Exponent](NullSections/Exponent.lean): the comparison of the three masses of Sections 4.3 and 5.4. [ExpUpper](NullSections/ExpUpper.lean) and [ExpLower](NullSections/ExpLower.lean) bound the pairing from both sides, and [ExpRecords](NullSections/ExpRecords.lean) sorts the samples by the sizes of their masses.
4. [ExceptCore](NullSections/ExceptCore.lean): the numbers of Section 5.4 and the contradiction with step 4 above.

Theorem 1.2 for `j ≥ m` is the same argument with Lebesgue measure on the matrices ([NoTest](NullSections/NoTest.lean)). For `k ≤ 2j` the ball bound is enough ([SmallCore](NullSections/SmallCore.lean), Section 4.1).

## Theorem 1.3

[PointFirst](NullSections/PointFirst.lean) follows Section 6. The projected density is cut off at height one and decomposed into smooth pieces ([PtMollify](NullSections/PtMollify.lean)). On average over the planes a piece of high frequency has small averages ([PtAverage](NullSections/PtAverage.lean)), so few matrices are bad for a given point ([PtBad](NullSections/PtBad.lean)). For the other matrices all averages are small, and then the density vanishes at a point with a null section ([PtConclude](NullSections/PtConclude.lean)).

## Proposition 1.4

[Sharp](NullSections/Sharp.lean) uses the `(m+j)`-fold product of a compact null set of dimension one with itself. Section 2.4 of the paper takes the product of one such set with a cube.

## Differences from the paper

- The mollifiers of Sections 3 to 5 are Gaussians, and the masses are those of dyadic cubes.
- The paper cites the slicing theorem of Hong, Liang and Shen. The library proves the estimate directly, by Fourier integrals over the matrices.
- The example for Proposition 1.4 is a product of null sets of dimension one, without a cube.
- Theorem 1.2 for `j > m` is a case of the argument for Theorem 1.5. The paper treats it in Section 4.1 with the ball bound alone.
- Lemmas 4.1 and 5.3 are one theorem on limits of pairings, without a continuous density.
- Lemma 6.1 is not stated for all planes at once. The library works with a measure on the matrices for each point.

## The last step

[Main](NullSections/Main.lean) passes from the matrices to the Grassmannian. [Statements](NullSections/Paper/Statements.lean) contains the printed results, and [Remarks](NullSections/Paper/Remarks.lean) two remarks of the introduction.

## What the checks mean

Lean's kernel checks every proof. The [axiom report](PrintAxioms.lean) shows on which axioms the main theorems rest: propositional extensionality, classical choice and the soundness of quotients, the three standard axioms of Lean. The comparison file repeats the definitions and the seven statements with open proofs. Comparator checks that the library proves exactly these statements. It cannot compare a Lean statement with the text of the paper. For that, read the definitions and the statements.

The project uses Lean 4.37.1 and Mathlib 4.37.1. See [third-party code](THIRD_PARTY.md) for the included files of others.
