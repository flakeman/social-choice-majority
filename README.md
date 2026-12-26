# Weighted Majority Rule Axioms in Lean 4 (`Mathlib4`)

[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

Machine-checked formalization of **weighted majority voting axioms** over `ℝ` (`Mathlib4`) in **Lean 4** (`leanprover/lean4:v4.38.0-rc2`), proving **neutrality**, **monotonicity**, and **Pareto unanimity**, accompanied by Python Monte Carlo verification (`10,000` random elections).

**Author:** Vladimir Kulanov (`flakeman`)  
**Domain:** Social Sciences & Law / `Social Choice Theory`

## Formalized Theorems (`Module/Proof.lean`)
1. `margin_neutral` — flipping every ballot negates the social margin.
2. `margin_monotone_head` — raising a voter's preference never decreases the margin.
3. `margin_pareto` — if every voter prefers A (`v > 0`) and total weight > 0, then A strictly wins (`totalMargin > 0`).
4. **`majority_rule_e2e`** — end-to-end theorem combining neutrality and Pareto unanimity.

### Verification Status
- `lake env lean SocialChoiceModel.lean` → **exit code `0`** (0 errors, 0 warnings, 0 `sorry`, 0 `admit`).
- `#print axioms` → `[propext, Classical.choice, Quot.sound]`.

## Numerical Verification (`simulate.py`)
- **Unanimous margin:** `+6.1`
- **Split margin:** `-1.25`, **flipped margin:** `+1.25`
- **Monte Carlo (`10,000` random elections):** `max_neutrality_error = 0.0`, `pareto_violations = 0`, `mono_violations = 0`.

![Majority Margins](majority_margins.png)

## Quick Start
```bash
git clone https://github.com/flakeman/social-choice-majority.git
cd social-choice-majority
lake env lean Module/Proof.lean
python simulate.py
```
