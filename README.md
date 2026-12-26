# Weighted Majority Rule & Social Choice Axioms Library in Lean 4 (`Mathlib4`)

[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25655294.svg)](https://doi.org/10.5281/zenodo.25655294)

An idiomatic **Lean 4 / Mathlib4** (`ℝ`) formalization of **weighted majority voting axioms** (`leanprover/lean4:v4.38.0-rc2`), accompanied by Python Monte Carlo verification (`10,000` random elections) and plots.

**Author:** Vladimir Kulanov (`flakeman`)  
**Domain:** Social Sciences & Law / `Social Choice Theory`

## Library Overview (`SocialChoiceLibrary.lean` / `Module/Proof.lean`)

**3 documented types:** `VoterBallot`, `ElectionSummary`, `DecisionOutcome`.

**10 verified theorems (0 `sorry`, 0 `admit`, 0 warnings):**
1. `totalWeight_nonneg` — non-negativity of total voting weight.
2. `totalMargin_append` — margin additivity over merged electorates.
3. `totalWeight_append` — weight additivity over merged electorates.
4. `margin_neutral` — reversing every preference negates the net margin.
5. `flipBallots_involutive` — double flipping restores the original profile.
6. `margin_scale_weight` — positive homogeneity under weight scaling `c ≥ 0`.
7. `margin_monotone_head` — raising a voter's preference never decreases the margin.
8. `margin_pareto` — unanimous preference with positive weight guarantees `0 < margin`.
9. `zero_weight_counterexample` — formal proof that unanimity fails if total weight is zero.
10. **`majority_rule_e2e`** — end-to-end theorem combining neutrality, double-flip invariance, and Pareto unanimity.

### Verification Status
- `lake env lean SocialChoiceLibrary.lean` → **exit code `0`** (`0` errors, `0` warnings, `0 sorry`, `0 admit`).
- `#print axioms` → `[propext, Classical.choice, Quot.sound]`.

![Majority Margins](majority_margins.png)

## Quick Start
```bash
git clone https://github.com/flakeman/social-choice-majority.git
cd social-choice-majority
lake env lean SocialChoiceLibrary.lean
python simulate.py
```

## Citation
```bibtex
@software{kulanov2026_social_choice_majority,
  author = {Kulanov, Vladimir},
  title = {Weighted Majority Rule and Social Choice Axioms Library in Lean 4},
  version = {2.0.0},
  year = {2026},
  doi = {10.5281/zenodo.25655294},
  url = {https://github.com/flakeman/social-choice-majority}
}
```
