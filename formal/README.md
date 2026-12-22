# Lean sources for lengths 4k+2

These 57 files prove, for every integer k >= 1, the upper bound for all
admissible codes of length 4k+2 and weight 4 and its attainment. They do not
cover lengths 4k.

On 22 December 2026, `formal/verify.sh` passed with the official
Lean 4.19.0 distribution (commit 6caaee842e94), with exit code 0 and no warnings.
`check_packet.py` compares the 57 sources with `RECORDED.sha256` from earlier
builds. It does not invoke Lean.

The prefix R108 in some file and namespace names is an internal project label.

| Directory | Final declaration | Content |
|---|---|---|
| `rotation` | `CardsP.binary_exact` | First proof. Four cyclic gaps, then concrete bit strings. |
| `partition` | `R108.Maximum.maximum` | Second proof. A partition containing the code and its logarithmic coefficients. |
| `bridge` | `CardsPStage2.admissible_iff`, `CardsPStage2.value_eq` | Same admissibility condition and same value in both proofs. |

The records list `propext`, `Classical.choice` and `Quot.sound` as the only
axioms of `CardsP.binary_exact` and `R108.Maximum.maximum`. A search of the
sources found no `sorry`, `native_decide` or `axiom` declaration. Only the
library shipped with Lean is imported. No Mathlib checkout is needed.

In `CardsP`, positions are counted from the right end. A code is a list of
distinct words, so its length is its number of words. The empty list is allowed.
`CardsP.value k` is `(16*k^3 - 3*k^2 - k)/6 + (k/2)*(k-k/2)` in natural numbers,
which equals M at n = 4k+2.

To check the sources yourself, put `lean` 4.19.0 on `PATH` and run

```bash
bash formal/verify.sh
```

from the distribution root. The comment on line 3 of the script predates
the successful run on 22 December 2026. The build order in `partition/ORDER` is the recorded one.
Comments in the sources are kept as they were, so that the digests still apply.
