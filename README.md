# A Counterexample to a Natural Strengthening of Connelly’s Blooming Conjecture

Adam Henriksson · [Preprint](paper.pdf) · [Zenodo](https://zenodo.org/records/25740485) · [Statements](Challenge.lean) · [Proofs](Solution.lean)

A **blooming** moves a folded polyhedral net continuously into the plane while the plates remain rigid and the hinges stay attached. The net here comes from a single cut through all eight vertices of a right prism with a unit square base. At every positive height the cut disk has an injective planar development. Yet for all sufficiently small heights, no collision-free motion from the folded state reaches **any** planar placement. Each of the 16 hinges may turn in either direction and reverse course.

The choice of cut matters. [Miller and Pak, Conjecture 9.12](https://www.math.ucla.edu/~pak/papers/FoldLI.pdf) ask whether each convex polyhedron has *some* net that blooms monotonically. [Demaine and coauthors](https://erikdemaine.org/papers/Blooming_GC/paper.pdf) prove that the source unfolding blooms and that further cuts can make any net bloom. [Demaine and O’Rourke, Theorem 2](https://arxiv.org/abs/2612.32785v1) give a monotone blooming of this prism with suitable edge cuts. The prescribed cut here crosses face interiors. The question for prescribed edge unfoldings is separate ([Pak, Conjecture 8.1](https://hexagonmath.org/pdf/2612.08946v1)).

## Comparison targets

- `SquarePrism.negative_answer` proves the literal negation of the [Open Math Agents assertion by @Dolcruz](https://github.com/lefttosolve2/open-math-agents/blob/36ff1f5735fc48ddce906f3806ddd9cc4b619412/statements/wp-connellys-blooming-conjecture.lean) that every given net of every full-dimensional convex polytope in three-space admits a blooming to its specified development.
- `SquarePrism.square_prism` supplies the family of counterexamples. A fixed pattern of 173 segments on a rational grid includes eight vertical links. At every positive height the cut is a simple arc between opposite top corners. The folded image of the disk interior is exactly the surface with the arc removed. Below a common positive height threshold, no blooming can end in any affine plane. The proof gives no numerical value for this threshold.

The public definition requires joint continuity of the motion in time and position. Boundary points may meet, while an interior point must remain distinct from every other point of the disk. [The transfer argument](Prism/OmaRigid.lean) yields a motion of the hinged plates with continuity in time at each material point and injectivity on the material interior.

## The proof of Theorem 1

The construction adapts [Pak’s paired branches and layer order argument](https://hexagonmath.org/pdf/2612.08946v1). Each branch has a narrow strip between two freely turning parallel hinges. The proof compares the order of layers at the first time both turns in a pair reach a threshold. Section 7 uses convergent subsequences, and the Lean proof uses ultrafilter limits.

| Result | Lean declaration |
| --- | --- |
| Simple cut and injective development for every positive height | [`Prism.development`](Prism/Development.lean) |
| 17 plates, 16 hinges and 173 cut segments | [`Prism.counts`](Prism/Counterexample.lean) |
| Displacement bound at every time, without an endpoint condition | [`Prism.Material.confinement`](Prism/UpperPlane.lean) |
| Obstruction and displacement bound with a common height threshold | [`Prism.full_statement`](Prism/Counterexample.lean) |

To see the obstruction, hold the central lower plate fixed. At each instant, one upper plate from each of two diagonally opposite pairs is noncoplanar with the central plate. Every point on each selected plate lies less than 0.0000101 from its initial position. The selection can vary with time. The plate counts and this quantitative bound are results of the proof library beyond the two comparison statements.

The optional command `python3 scripts/check_coordinates.py` compares all 87 rational coordinate pairs in Table 1 of [the manuscript](paper.tex) with the integer lists in [Prism/Cuts.lean](Prism/Cuts.lean) using exact fractions. The Lean proof checks its own integer certificates independently.

## Verification

[Challenge.lean](Challenge.lean) imports only Mathlib. Each proof placeholder corresponds to a theorem in [Solution.lean](Solution.lean), which imports the proof library independently. [comparator.json](comparator.json) lists the targets and permitted axioms. [formalization.yaml](formalization.yaml) records the correspondence with the paper.

The project uses Lean 4.37.1 and Mathlib at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. With Git, elan and Python 3.11 or later installed, run the following from the repository root.

```sh
python3 scripts/check.py
lake exe cache get
lake build Challenge Solution
python3 scripts/audit.py
```

The audit checks the transitive axiom dependencies of the comparison targets against `propext`, `Classical.choice` and `Quot.sound`. On Linux with Bubblewrap installed, `scripts/verify-comparator.sh` also runs Lean’s Comparator. The [preflight workflow](.github/workflows/preflight.yml) runs Palomar’s full mechanical checks.

[Sources and attribution](NOTICE.md) · [CC BY 4.0](LICENSE)
