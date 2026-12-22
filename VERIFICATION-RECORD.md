# Verification record

This record separates the proofs, the earlier internal checks and what the
files here recompute. [claims.json](claims.json) gives the assumptions and the
limits of each claim.

## Result and evidence

For every even n >= 6, the maximum number of words in a binary non-overlapping
code of length n and weight 4 is M = P - binom(k,2) + floor(k^2/4), where k =
floor(n/4) and P = (binom(n,4) - binom(n/2,2))/n. The bound holds for every
such code, including the empty one, and at each length n some code attains it.

The Lean proofs cover lengths n = 4k+2 with k >= 1 only. On 22 December 2026
the official Lean 4.19.0 distribution type-checked all 57 sources. For lengths
n = 4k with k >= 2 the evidence is the written proof, with finite upper bounds
at lengths 8 and 12.

Odd lengths, other weights, a classification of the maximum codes and a Lean
proof of the maximum for lengths 4k are outside the claims.

## Lean, lengths 4k+2 only

The earlier records concern two routes with separate sources.

* `CardsP.binary_exact` (2 files). For each k >= 1, every admissible list of
  distinct binary words has at most `CardsP.value k` words, and an admissible
  list of that size exists.
* `R108.Maximum.maximum` (53 files). The same two statements, obtained from one
  partition containing the given code.
* `CardsPStage2.admissible_iff` and `CardsPStage2.value_eq` (2 files) identify
  the two admissibility conditions and the two values.

Lean 4.19.0 accepted these sources from empty output directories, with
`propext`, `Classical.choice` and `Quot.sound` as the axioms of the two final
declarations. In a control, replacing the bound at k = 1 by 1 was rejected with
a type mismatch. That control belongs to the earlier builds.

On 22 December 2026, `bash formal/verify.sh` exited with status 0 and no
warnings using official Lean 4.19.0 (commit 6caaee842e94). Both final declarations
again used the three axioms listed above. Increasing the claimed attainment by
one in either route caused type checking to fail in separate copies. The script's
opening comment predates that run. The packet checker only compares digests.

## Internal independent checks

Each check first solved a separate statement of the problem without access to
the research side's proofs and results (blind stage). It was then compared with
them (open stage). The checks were made within the research team. They are not
external peer review, and they predate this English edition.

| Subject | Range | Outcome recorded |
|---|---|---|
| Theorem, lengths 4k+2 | all k >= 1 | Upper bound and attainment agree. The second Lean route was transferred to the statement fixed in the blind stage. |
| Small cases | lengths 6 and 14 | Exhaustive over subsets at length 6. Orbits, strict words and all 8 splits at length 14. |
| Reduction and attribution | lengths 4k+2 | The reduction to partitions agrees. Attribution was accepted for the versions read, with the reservations below. |
| Theorem, lengths 4k | all k >= 2 | Upper bound and attainment agree, as does the condition for equality within an admissible code. No list of maximum codes. Written proofs only. |
| Small cases | lengths 8 and 12 | Orbits, finite upper bounds and explicit codes agree. |

## What the replay recomputes

`replay/run.py` produces [TABLES.md](TABLES.md).

* For the nine even lengths from 6 to 22 it enumerates the primitive orbits,
  evaluates the formula, builds the code of Section 1 and compares every ordered
  pair at every proper length. This shows that the stated number of words is
  attained at those lengths. It gives no upper bound there.
* At length 6 it goes through all 32,768 subsets, so the maximum is exact.
* At lengths 8 and 12 it bounds every admissible code by primitive orbits. At
  length 12 it also finds, for either first letter, three orbits that cannot be
  represented together. The bounds 8 and 39 meet the explicit codes.
* At length 14 it counts attainment within the stated construction. The upper
  bound 69 for all codes comes from the theorem.

The computations do not prove the theorem for all even lengths.

## What the checker compares

`check_packet.py` checks the file list, the digests, the Lean digests, the
structure of `claims.json`, the rerun against `TABLES.md`, the nine values and
the statements in the texts, and four marked passages of `paper.tex` including
the formula of the theorem. The PDF and changes.md are required. With pdftotext it
also reads the table from the PDF. It does not interpret other mathematical
text. Digests identify bytes relative to the supplied list and do not
authenticate the publisher.

## Literature

The maximum of 8 at length 8 was already known. In the sources consulted
through 22 December 2026, we found no theorem giving the maximum for binary
non-overlapping codes of weight 4 for all even lengths n >= 6. The full texts
of Wang, Fang and Feng, of Qin and Luo, and of Qin, Luo and Chen were not read.
No priority is claimed.

Stanovnik, Moškon and Mraz report the maximum at length 8 in Table 1 of their
paper on almost balanced codes. Bilotta, Pergola and Pinzani give an eight-word
code in Figure 3.11.

The one-step citation search of 5 December 2026 followed works directly citing one paper of Stanovnik, Moškon and
Mraz through OpenAlex, Semantic Scholar and OpenCitations. With one further work
found through OpenAIRE there were 15 candidates, and at least one version of 12
was read. For the three unread works, a further check on 14 December 2026 and a
search of arXiv by title and author on 21 December 2026 found no freely readable
text. The further search on 22 December covered fixed weight, balanced codes,
cross-bifix-free sets and mutually uncorrelated codes. Section 4 distinguishes
the rotation argument from the printed formula in Proposition 5 and cites the
earlier correction to Proposition 9.

## Use of AI

OpenAI Codex helped derive the bounds and constructions, drafted proofs and
Lean source files, ran computations and independent internal checks, and edited
the manuscript. Anthropic's Claude Fable identified the common rotation
argument for the two length classes and checked finite examples. Claude also
prepared the English manuscript and the Python replay and surveyed the
literature. Claude Opus 5.6 independently checked the English draft within the
team. The records do not give model versions for every task. Tatsuhiko Takimoto
is responsible for the claims and the choice of sources.
