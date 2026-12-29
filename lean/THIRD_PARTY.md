# Third-party code
<!-- version 1.00 - Name the two sources, their licenses and the changed lines. -->

- **PaperLib.** The four files in `third_party/PaperLib/` come from [Google DeepMind Formal Papers](https://github.com/google-deepmind/formal-papers/tree/a83cc06f548cf3e81555fba2de928e8d66fbe8e5/PaperLib) at commit `a83cc06f548cf3e81555fba2de928e8d66fbe8e5`, under [the Apache License 2.0](third_party/LICENSE-PaperLib). They are unchanged. The proof uses Frostman's lemma.
- **Descriptive set theory.** The three files in `NullSections/External/` come from [Lean Pool](https://github.com/LeanPool/lean-pool/tree/ede55b0455a05c132cc423ba48e64d36c0958b00/LeanPool/BicausalOT/BicausalOT/DescriptiveSetTheory) at commit `ede55b0455a05c132cc423ba48e64d36c0958b00`. Their author is KT. Wu, under [the Apache License 2.0](third_party/LICENSE-LeanPool). Two of them (`Tree.lean`, `AnalyticSigmaAlgebra.lean`) have a changed import line, and one line of a comment is left out in `AnalyticSet.lean`. A note in each file says so. The proof uses the Jankov–von Neumann uniformization theorem.

Lake fetches [Mathlib](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf) on its own terms. The manifest records the revisions of all dependencies.
