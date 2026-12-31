# A finite planar projection bound from derivative splines and chambers
Preprint Rev01. Kotaro Tanzawa, independent researcher, Japan. AI-assisted unrefereed ordinary proof. 

Theorem: suitable generic fixed 53 planar linear rows separate every real point multiset of size at most 67,493,339. This is a sufficient count, not an exact minimum, and not a statement that every direction list succeeds. On 67,108,865–67,493,339 the fixed F6 V5.2 ceiling is 55. The published Core03 polynomial criterion already certifies 54, and cannot certify 53 throughout the interval. The published Lester–Sørensen v4 Eq. (1c) sufficient criterion gives 428 on this interval. These are guaranteed upper bounds, not measured speed nor optimal direction counts.

Read paper/Planar53.pdf (English self-contained proof) and .tex. Section 2 proves the spline count for arbitrary prescribed matching edges, Section 3 combines rational-function derivatives with chamber constraints and signed degree reflection, and Section 4 refines the chamber count with pencils/cosets and closes the exact finite arithmetic. Section 5 records the cited antecedents and AI roles. This proof includes no predecessor archive, Lean sources/dependencies or experimental high-dimensional claim. No formal Lean verification of the full theorem or human peer review is claimed.

## Reproduction (offline)
From this directory:

    python3 -E -B verify.py

Checks the SHA256 manifest and four deterministic scripts, including exact rational interval comparison with LS; -O and -OO are rejected. Python 3.10+ standard library only. The finite scripts certify identities and numerical inequalities, not the entire geometric proof. A surviving relaxed degree profile is not a collision.

The paper was extracted and reconstructed from a larger author-directed AI-assisted research effort, with no claim of new priority, and with public antecedents separately cited. The scope is exclusively the planar theorem. File-specific license terms are in LICENSES/README.md.
