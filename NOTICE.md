# Sources and attribution

Adam Henriksson, [A Counterexample to a Natural Strengthening of Connelly’s Blooming Conjecture](https://doi.org/10.5281/zenodo.25740485). Theorem 1 and its application in §9, revised 29 December 2026.

Original material and adaptations © 2026 Adam Henriksson. Distributed under [Creative Commons Attribution 4.0 International](LICENSE). Cited works and dependencies retain their respective licences.

The Prism library and its integer certificates come from the Lean sources accompanying the revised paper. OpenAI Codex (GPT-6) adapted the library to Lean’s module system, added the comparison statements and proofs, and prepared the documentation and verification scripts. The port changes imports and declaration visibility, including access to the sorting definitions used by the certificates in Prism/Positive.lean. The coordinate check uses the repository paths. Local checks covered the proofs, exported declarations and coordinates.

The source archive supplied for this version has SHA-256 digest `63ea673101c46ffa234797453247d780bcdd27c3e2ea593fc59a34fa7e9af755`. [Source file digests](provenance/inputs.tsv) identify the original Lean files. [Repository digests](provenance/SHA256SUMS) cover the submitted files except the checksum list itself.

## Open Math Agents

The definitions and statement adapted from [Continuous blooming of a given convex polyhedral net](https://github.com/lefttosolve2/open-math-agents/blob/36ff1f5735fc48ddce906f3806ddd9cc4b619412/statements/wp-connellys-blooming-conjecture.lean) by @Dolcruz are copyright 2026 Guillaume Baud and the Left to Solve contributors. These portions of [Prism/Public.lean](Prism/Public.lean), [Challenge.lean](Challenge.lean) and [Solution.lean](Solution.lean) retain the [Apache License 2.0](LICENSE-Open-Math-Agents.txt). See the [original attribution notice](NOTICE-Open-Math-Agents.txt).

The adaptation specializes imports and adjusts declaration visibility. The library names the universal assertion `EveryNetBlooms`. The comparison modules use the `SquarePrism` namespace, document the definitions and negate the assertion with its original quantifier order. They also state the separate geometric result for the square prism.
