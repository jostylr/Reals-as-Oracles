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
