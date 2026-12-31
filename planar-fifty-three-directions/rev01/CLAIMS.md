# Claim–proof–verification map

| Claim | Proof | Finite check and limit |
|---|---|---|
| Some fixed 53 real planar rows separate all point multisets through 67,493,339 | §§2–4: edge deletion and degree recurrence, derivative lift, chamber count and signed reflection, pencil/coset refinement, finite specialization | Exact identities and bounds in code/check_fan.py, check_pencils.py. Ordinary geometry and finite matching specialization are not Lean-certified. |
| Two fewer than the F6 V5.2 ceiling on 67,108,865–67,493,339 | Arithmetic: 2^54 < (2n)^2 ≤ 2^55; 53 suffice | check_pencils.py. Not the minimum. |
| One fewer than Core03 polynomial criterion (54) | Exact P(T)=19/192 for m=54,T=1/8 at upper endpoint; at m=53, P(T)≤1/4 so criterion fails even at lower endpoint | prior_ls.py. Limit of criterion, not a lower bound. |
| LS v4 (1c) comparison: 428 over this interval | Positive-factor monotonicity in n plus exact interval arithmetic at both endpoints | prior_ls.py. Failure of the published criterion below 428 is not a lower bound on the true optimal row count. |
| Necessity of extra geometry beyond a few scalar constraints | Reflective finite degree-list controls | profile_controls.py. These are constraints-only countermodels, not actual point collisions. |
| Prior work/role | §5 and PRIOR_WORK.md | No exhaustive novelty certification, no human peer review, no new full theorem Lean proof. |
