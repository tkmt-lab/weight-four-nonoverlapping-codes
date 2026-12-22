# Editorial changes for version 1.0.0

These locations refer to the distributed sources. The theorem, arguments,
computed values, Lean sources and replay are unchanged.

## Major reader comments

1. **Credit at length 8.** The paragraph below the table separates the
   computer search establishing the maximum from the earlier eight-word
   example (paper.tex:256–257, README.md:96–98).
2. **Release labels.** The version and date appear in paper.tex:22,
   README.md:3 and 130, CHANGELOG.md:1–3, CITATION.cff:5–6 and 18,
   and .zenodo.json:5–13. The status is released in claims.json:3
   and PROVENANCE.json:3. The PDF is included (PROVENANCE.json:9).
   A release identifier will be available after deposit.

## Minor reader comments

1. **Survey scope.** The follow-up search covered the formula for all even
   lengths from 6, including the class divisible by four. We therefore give
   that scope, credit the known value at 8 and leave priority open
   (paper.tex:309–320, claims.json:16 and 149–164, README.md:91–98,
   .zenodo.json:11, VERIFICATION-RECORD.md:89–107).
2. **Independent checks.** The two stages took place within the team.
   External peer review remains separate (paper.tex:266–267).
3. **Terminology.** Added both alternative names (paper.tex:27). We omit
   the optional historical attribution to Gilbert and Levenshtein because
   we did not verify the original passages for this edition.
4. **Henry.** Added the initial K. from the registered author name
   (paper.tex:354).
5. **Journal pagination.** Used the supplement pagination S591–S616,
   consistent with Proposition 3 on S596 (paper.tex:292 and 346).
6. **Gap.** Specified the starting and ending letters and the cyclic
   reading convention (paper.tex:72).
7. **Lean declaration.** Separated the upper bound returned by the first
   component from the partition used in its proof (paper.tex:225–228).
8. **Python.** Gave the CI version alongside the local versions (README.md:14–16).
9. **Names.** Explained the prefix in the Lean files (formal/README.md:12).
10. **AI contributions.** Identified the work on derivations, proof drafts,
    formalization, computations, writing and internal checks
    (paper.tex:322–330, README.md:108–118, VERIFICATION-RECORD.md:109–117,
    .zenodo.json:11).

## Literature review

1. **Known special case.** Cited Table 1 of Stanovnik, Moškon and Mraz
   and Figure 3.11 of Bilotta, Pergola and Pinzani (paper.tex:256–257).
2. **Printed formulas.** Cited Google DeepMind's notes 3 and 4. We use
   the rotation argument from Proposition 5 and the joining condition
   from Construction 4 (paper.tex:293 and 302–306).
3. **Search limits.** Recorded the 22 December search, the three unread
   texts and the limit on priority (minor comment 1 and paper.tex:313–320).
4. **Paths and rotations.** Credited the path construction, Bizley's count
   via the strict-path formula preceding Proposition 4.5 in Birmajer, Gil
   and Weiner, and Levy and Yaakobi's Theorem 8.1 (paper.tex:294–300).
5. **Blackburn.** Kept the verified v2 locator, Section 3.1, where the
   cited identity appears as equation (7) (paper.tex:186 and 348–350).
6. **Henry.** See minor comment 4.

## Verification

The 22 December type check covers only lengths 4k+2
(VERIFICATION-RECORD.md:22–43). The original build script retains its
pre-check comment. Both this file and the PDF are required in the inventory
(check_packet.py:19–25). Only PDF text extraction depends on Poppler.
