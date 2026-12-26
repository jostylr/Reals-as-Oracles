# History

## Revise the seven papers and book, split out spacetime and verify the Lean proofs

Requested 2026-12-24T13:24:22Z · Review Paper Materials

Separate the mathematical construction of lines and walls from the spacetime applications. Expand the accounts of compatibility, completion, and calculus from walls. Revise the real-number papers, the 15-chapter book and its solutions. Give the seven papers consistent filenames and update the reading guide, references and PDF build.

Add the Lean proof of the chronology formula in spacetime Proposition 2.1. Limit automatic proof checks to Lean-related changes on main and its pull requests. Keep manual runs available and preserve the separate manual and papers-* PDF releases. Clear 40 warnings across 14 files without disabling any linter.

Checks on Lean 4.37.1 with the pinned Mathlib cache
- Clean build of all six libraries and 139 modules in 165.86 seconds with zero warnings. Cached build in 3.33 seconds.
- Audit of 5,366 theorems in 3.06 seconds. Only propext, Classical.choice and Quot.sound were used.
- Checked all 520 problem and solution pairs, 652 numerical statements and 48 RatCalc examples. Built the seven papers and both book volumes. Git diff checks passed.

Scope and review notes
- The audit covers the formalized statements. The new compatibility and calculus arguments still need mathematical review in the manuscripts.
- Unused typeclass assumptions were dropped from several lemmas. Callers using named arguments to closure_jump or union_attained should note the new names _hα, _hw and _hN.
- The original paper checkout on main at dbacf36 already contains the first four commits as unstaged and untracked files. All 255 project files matched 379aa78 at submission. The fifth commit adds the warning fixes in this bundle. Save as local branch preserves the checkout. Account for those matching edits before merging.

### ratmath/paper · codex/papers-walls-and-calculus (bundle)

- `48e832cbff` Split the geometry papers, develop calculus from walls and revise the book
- `099ba55366` Rename the manuscripts and use hyphens in filenames throughout the paper project
- `641c3b89cc` Limit automated proof checks to Lean changes on main and its pull requests
- `379aa78cb3` Link the verified chronology proof for spacetime Proposition 2.1
- `21297c2b6c` Resolve 40 Lean warnings across the six-library build

## Restore PDF downloads beside the seven LaTeX source links

Requested 2026-12-24T13:57:37Z · Review Paper Materials

Keep each paper title linked to its TeX file and add a parenthesized PDF download from the latest GitHub release. Verified all seven source paths and matched their PDF filenames to uploaded assets in papers-2026-12-24-4. Only README.md changed. Future releases need to retain these filenames.

### ratmath/paper · codex/current-paper-pdf-links (bundle)

- `5a9b3ca479` Restore direct PDF links for all seven current papers

## Open Chapter 7 with fake oracles and address the manuscript reviews

Requested 2026-12-25T15:04:20Z · Review Paper Materials

Adds verified latest-release links for both book volumes and a terminology guide. Chapter 7 starts with five impostors. Other edits clarify proofs and examples, tighten bisection counts, add references and diagrams and update the Lean correspondence tables. Preserves the seven papers and the book structure. All nine PDFs built without unresolved references or overfull boxes. Checked 520 exercise pairs, 654 numerical statements and 48 RatCalc examples. Lean built in 89.80s with a warm cache. Audit passed for 5,781 theorems in 3.07s. No Lean source changes. The independent rational root construction remains a proposed follow-up. The release links will serve the previous PDFs until a new release is built.

### ratmath/paper · codex/paper-review-and-oracle-intro (bundle)

- `fa2898f453` Introduce the five rules through fake oracles and link the book and solutions PDFs
- `43ebb73436` Clarify the seven papers and align the Lean correspondence notes

## Prove nth roots directly from the five rules in Lean

Requested 2026-12-25T16:40:30Z · Review Paper Materials

Construct the nonnegative nth root for every positive degree over any Archimedean ordered base field. Prove the power identity, uniqueness and recovery of perfect powers directly. Compare with the existing realIso construction over the rationals separately. The audit now rejects dependencies on ℝ, realIso or the old root in the direct proofs. Warm-cache lake build passed without warnings in 83.65s. Audit checked 5,802 theorems in 4.26s using only the three standard axioms. Checked five boundary cases and confirmed the audit rejects an intentional dependency on the old root. Degree zero and negative radicands are outside this construction.

### ratmath/paper · codex/direct-nth-roots (bundle)

- `0007d88ad4` Construct nonnegative nth roots by the five rules and prove the power identity

## Explain the direct root proof and make the case for betweenness

Requested 2026-12-25T17:11:01Z · Review Paper Materials

Proposition 11.5 in the paper and Section 9.4 in the book derive the power identity using a rational power in any gap. The Lean README now starts with notable results, proof strategies and dependencies. A separate commit adds the short essay Let the ruler ask the first question and a README link. Built nine PDFs and checked the revised pages, local README links, 520 problem and solution pairs, 655 numerical statements and 48 RatCalc examples. Lean build and independent root audit passed for 5,802 theorems. No Lean source changes. The revised PDFs require a new release to appear on GitHub.

### ratmath/paper · codex/explain-direct-roots (bundle)

- `a90933c7a9` Prove the root equation in the paper and book and map the Lean results
- `182a32e627` Make the case for teaching real numbers with a ruler

## A field from intervals that fail distributivity

Requested 2026-12-25T18:12:17Z · Review Paper Materials

Add a companion essay for mathematicians on rational witnesses, the Identities Theorem and the arithmetic of relations. Link it alongside the original teaching essay. Checked the example and links, compared the argument with Section 11 and the Lean proof, and ran git diff --check. Markdown only. The previous review was already merged.

### ratmath/paper · codex/identities-essay (bundle)

- `4a5d16e59d` Make the case for betweenness through the Identities Theorem
