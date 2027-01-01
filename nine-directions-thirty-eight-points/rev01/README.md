# Nine fixed directions separate planar multisets through 38 points

Kotaro Tanzawa · Independent Researcher, Japan  
D38 Rev01 · 1 January 2027 · Unrefereed manuscript

Kotaro Tanzawa takes responsibility for this work. The paper and [RIGHTS.md](RIGHTS.md) describe the contributions of OpenAI ChatGPT/Codex and the scope of verification.

## Result and scope

One real nine-by-two matrix can distinguish every planar multiset of size at most 38 using the multiset of scalar values in each row separately, with every occurrence counted. This works throughout a nonempty Zariski open set of matrices. Another argument gives the single integer list with first three rows (1,0), (0,1), (1,1) and remaining rows (1, 2^(75·38^j)) for j = 0 through 5. This particular list need not belong to the open chart used first.

D37 Rev01, Theorem 2, gives a collision at 30 for **every** eight-row list. Common padding yields the minimum m₂(n) = 9 for each n from 30 through 38. There is also a collision at 59 for **every** nine-row list. The pair may depend on that list. The sizes 39 through 58 remain undecided here. The eight-row separation problem at 29 plays no role.

Start with [the paper](D38_Rev01_EN.pdf) and [the dependency table](D38_01_Dependencies.csv). Chapter 1 explains the arithmetic and geometric changes at the endpoint. Chapters 2–9 justify the necessary conditions and their exclusion. Chapter 10 derives fixed lists and compares the results. The public mathematical input is [D37 Rev01](https://doi.org/10.5281/zenodo.25847622). Its [dependency notes](reference/D37_Use.md), [94-file map](reference/D37_Members.csv) and complete archive pin the exact edition. The parent’s Theorem 1 at the same independent slopes is an input.

## Finite checks

[REPRODUCE.md](REPRODUCE.md) describes the commands, inputs and limitations. The necessary-condition census contains 1,441 records. The [decision table](data/readings1452.csv) has one row per reading. Eleven indices have two readings. At (R,S)=(11,24), the 109 indices give 110 readings. The rank-three cases there do not require fifth-moment descent. A separate group of 74 records uses the codimension-five upper bound. All records are evaluated at the current mass.

The proof is mathematical with finite checks. A separate AI-assisted adversarial assessment reviewed the preceding draft. It found no fatal gap or general-position counterexample. No independent human referee report or end-to-end formalization is claimed. The six Lean lemmas concern arithmetic only. See [the scope of the checks](REPRODUCE.md) and the last page of the paper for the limits and the contributions of OpenAI ChatGPT/Codex.

## Sources and status

[Version records and comparison](sources/Source_notes_EN.md) · [Zhao and Fano overlap](sources/Zhao_EN.md) · [Zenodo and DataCite timestamps](sources/Zenodo.csv).

The local literature comparison gives no assurance of novelty or priority. See [RIGHTS.md](RIGHTS.md) and [FILES.csv](FILES.csv) for file-level terms and scope. Kotaro Tanzawa licenses his original text, exposition and data under CC BY 4.0 and his original code under MIT to the extent that he can grant those rights. The licences exclude third-party material and rights of uncertain ownership. D37 and the fonts retain their own terms and notices.

