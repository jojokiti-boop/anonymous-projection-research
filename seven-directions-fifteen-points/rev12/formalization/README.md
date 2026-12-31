# Ordinary real sets: integrated formalization
This supplements Revision 12 of the ordinary-set theorem. The 13 earlier proof modules are copied from the public Rev07 source; FanoNodup and FanoOrdinaryPadding are the added modules. FinalAudit displays the main theorem types. Both have only the three standard axioms propext, Classical.choice, Quot.sound in the recorded Lean audit. The theorem with rational/integer lattice points and the signed seventh-moment formula are not formalized by these modules.

The 15 proof modules and statement audit compiled using Lean 4.24.0 (797c613eb9b6d4ec95db23e3e00af9ac6657f24b), Mathlib f897ebcf72cd16f89ab4577d0c826cd14afaafc7, and its exact dependency commits, with prebuilt dependency objects. This is not a verified cold build of Mathlib itself or a separate proof kernel. Run the replay script with MATHLIB_ROOT set to that exact Mathlib source and compiled dependency cache and the matching Lean executable on PATH. It checks the 15 proof modules and rejects the three negative substitutions. Source modules and negative controls are unchanged from the final integrated audit. No dependency sources, executable objects or toolchains are distributed.

The code is under MIT, see ../LICENSE-CODE.txt; provenance/REV07_LICENSE-CODE.txt retains the earlier license. Third-party dependencies retain their respective terms.

The included src/lakefile.toml is the earlier Rev07 configuration; replay.sh is the canonical command for the full 15-module set.
