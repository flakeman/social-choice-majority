import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Weighted Majority Rule & Social Choice Axioms Library

An idiomatic Lean 4 / Mathlib4 formalization of weighted majority voting axioms
over `ℝ` for finite voter profiles.

## Main Definitions
* `VoterBallot`: Non-negative voting weight `w ≥ 0` and real preference score `v`.
* `ElectionSummary`: Bundled total weight and net margin of an election.
* `DecisionOutcome`: Inductive outcome type (`winA`, `tie`, `winB`).
* `totalMargin`, `totalWeight`, `flipBallots`, `scaleWeights`.

## Main Results
* `totalWeight_nonneg`: Total weight is always non-negative.
* `totalMargin_append` / `totalWeight_append`: Exact additivity over merged electorates.
* `margin_neutral`: Reversing every preference negates the net margin.
* `flipBallots_involutive`: Flipping all ballots twice restores the original profile.
* `margin_scale_weight`: Scaling all weights by `c ≥ 0` scales the margin by `c`.
* `margin_monotone_head`: Raising a voter's preference never decreases the margin.
* `margin_pareto`: Unanimous preference with positive total weight guarantees `0 < margin`.
* `zero_weight_counterexample`: Unanimity alone fails if total voting weight is zero.
* `majority_rule_e2e`: End-to-end theorem combining neutrality, double-flip, and Pareto unanimity.
-/

namespace SocialChoice

/-- A single weighted voter ballot with non-negative weight `w` and preference `v`. -/
structure VoterBallot where
  /-- Voting power / stake weight (`w ≥ 0`). -/
  w : ℝ
  /-- Signed preference (`v > 0` prefers A, `v < 0` prefers B, `v = 0` abstains). -/
  v : ℝ
  hw : 0 ≤ w

/-- Summary statistics of an election profile. -/
structure ElectionSummary where
  weight : ℝ
  margin : ℝ

/-- Discrete social choice outcome for a binary election. -/
inductive DecisionOutcome where
  | winA
  | tie
  | winB
  deriving DecidableEq, Repr

/-- Total weighted margin in favor of candidate A. -/
def totalMargin : List VoterBallot → ℝ
  | [] => 0
  | b :: rest => b.w * b.v + totalMargin rest

/-- Total voting weight of all participants. -/
def totalWeight : List VoterBallot → ℝ
  | [] => 0
  | b :: rest => b.w + totalWeight rest

/-- Flip every voter's preference between candidates A and B. -/
def flipBallots : List VoterBallot → List VoterBallot
  | [] => []
  | b :: rest => ⟨b.w, -b.v, b.hw⟩ :: flipBallots rest

/-- Scale every voter's weight by a non-negative factor `c`. -/
def scaleWeights (c : ℝ) (hc : 0 ≤ c) : List VoterBallot → List VoterBallot
  | [] => []
  | b :: rest => ⟨c * b.w, b.v, mul_nonneg hc b.hw⟩ :: scaleWeights c hc rest

/-- Compute the election summary bundle. -/
def summarize (bs : List VoterBallot) : ElectionSummary :=
  ⟨totalWeight bs, totalMargin bs⟩

/-! ### Core Algebraic Properties -/

/-- Total voting weight is always non-negative. -/
theorem totalWeight_nonneg (bs : List VoterBallot) : 0 ≤ totalWeight bs := by
  induction bs with
  | nil => simp [totalWeight]
  | cons b rest ih =>
      simp only [totalWeight]
      linarith [b.hw, ih]

/-- Margin is additive when merging two electorates. -/
theorem totalMargin_append (xs ys : List VoterBallot) :
    totalMargin (xs ++ ys) = totalMargin xs + totalMargin ys := by
  induction xs with
  | nil => simp [totalMargin]
  | cons b rest ih =>
      simp only [List.cons_append, totalMargin, ih]
      ring

/-- Total weight is additive when merging two electorates. -/
theorem totalWeight_append (xs ys : List VoterBallot) :
    totalWeight (xs ++ ys) = totalWeight xs + totalWeight ys := by
  induction xs with
  | nil => simp [totalWeight]
  | cons b rest ih =>
      simp only [List.cons_append, totalWeight, ih]
      ring

/-- **Neutrality**: reversing every preference exactly negates the social margin. -/
theorem margin_neutral (bs : List VoterBallot) :
    totalMargin (flipBallots bs) = -totalMargin bs := by
  induction bs with
  | nil => simp [flipBallots, totalMargin]
  | cons b rest ih =>
      simp only [flipBallots, totalMargin, ih]
      ring

/-- Flipping all ballots twice recovers the exact original profile. -/
theorem flipBallots_involutive (bs : List VoterBallot) :
    flipBallots (flipBallots bs) = bs := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
      cases b
      simp [flipBallots, ih]

/-- **Positive homogeneity**: scaling all weights by `c ≥ 0` scales the margin by `c`. -/
theorem margin_scale_weight (c : ℝ) (hc : 0 ≤ c) (bs : List VoterBallot) :
    totalMargin (scaleWeights c hc bs) = c * totalMargin bs := by
  induction bs with
  | nil => simp [scaleWeights, totalMargin]
  | cons b rest ih =>
      simp only [scaleWeights, totalMargin, ih]
      ring

/-- **Monotonicity**: raising a single voter's preference never decreases the margin. -/
theorem margin_monotone_head (b : VoterBallot) (v' : ℝ) (rest : List VoterBallot)
    (hv : b.v ≤ v') :
    totalMargin (b :: rest) ≤ totalMargin (⟨b.w, v', b.hw⟩ :: rest) := by
  simp only [totalMargin]
  have hmul : b.w * b.v ≤ b.w * v' := mul_le_mul_of_nonneg_left hv b.hw
  linarith

/-! ### Pareto Unanimity & Counterexample -/

private theorem margin_nonneg_of_pos (bs : List VoterBallot)
    (hall : ∀ b ∈ bs, 0 < b.v) : 0 ≤ totalMargin bs := by
  induction bs with
  | nil => simp [totalMargin]
  | cons b rest ih =>
      have hbv : 0 < b.v := hall b (by simp)
      have hrest : ∀ x ∈ rest, 0 < x.v := fun x hx => hall x (by simp [hx])
      simp only [totalMargin]
      linarith [mul_nonneg b.hw (le_of_lt hbv), ih hrest]

/-- **Pareto unanimity**: if every voter prefers A (`v > 0`) and total weight is positive,
then candidate A strictly wins (`0 < totalMargin bs`). -/
theorem margin_pareto (bs : List VoterBallot)
    (hall : ∀ b ∈ bs, 0 < b.v) (hW : 0 < totalWeight bs) :
    0 < totalMargin bs := by
  induction bs with
  | nil => simp [totalWeight] at hW
  | cons b rest ih =>
      have hbv : 0 < b.v := hall b (by simp)
      have hrest_all : ∀ x ∈ rest, 0 < x.v := fun x hx => hall x (by simp [hx])
      simp only [totalMargin, totalWeight] at hW ⊢
      by_cases hbw : 0 < b.w
      · have hhead_pos : 0 < b.w * b.v := mul_pos hbw hbv
        have htail_nonneg : 0 ≤ totalMargin rest := margin_nonneg_of_pos rest hrest_all
        linarith
      · have hbw0 : b.w = 0 := le_antisymm (le_of_not_gt hbw) b.hw
        have hrestW : 0 < totalWeight rest := by linarith
        have htail_pos : 0 < totalMargin rest := ih hrest_all hrestW
        simp [hbw0]
        exact htail_pos

/-- **Counterexample without positive total weight**: unanimity alone does not
guarantee a strict win when all voter weights are zero. -/
theorem zero_weight_counterexample :
    ∃ bs : List VoterBallot, (∀ b ∈ bs, 0 < b.v) ∧ totalMargin bs = 0 := by
  refine ⟨[⟨0, 1, by norm_num⟩], ?_, by simp [totalMargin]⟩
  intro b hb
  simp only [List.mem_singleton] at hb
  rw [hb]
  norm_num

/-! ### End-to-End Theorem -/

/-- **End-to-end weighted majority rule theorem**:
simultaneously establishes neutrality, double-flip invariance, and strict Pareto unanimity. -/
theorem majority_rule_e2e (bs : List VoterBallot)
    (hall : ∀ b ∈ bs, 0 < b.v) (hW : 0 < totalWeight bs) :
    totalMargin (flipBallots bs) = -totalMargin bs ∧
    flipBallots (flipBallots bs) = bs ∧
    0 < totalMargin bs := by
  exact ⟨margin_neutral bs, flipBallots_involutive bs, margin_pareto bs hall hW⟩

#print axioms majority_rule_e2e
#print axioms margin_scale_weight
#print axioms totalMargin_append
#print axioms zero_weight_counterexample

end SocialChoice
