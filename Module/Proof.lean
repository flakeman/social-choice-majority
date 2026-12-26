import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace SocialChoice

/-- A single weighted voter ballot: non-negative weight `w` and preference score `v`
(`v > 0` prefers A, `v < 0` prefers B, `v = 0` abstains). -/
structure VoterBallot where
  w : ℝ
  v : ℝ
  hw : 0 ≤ w

/-- Total weighted margin in favor of candidate A over a finite list of voters. -/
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

/-- Neutrality: reversing every preference exactly negates the social margin. -/
theorem margin_neutral (bs : List VoterBallot) :
    totalMargin (flipBallots bs) = -totalMargin bs := by
  induction bs with
  | nil =>
      simp [flipBallots, totalMargin]
  | cons b rest ih =>
      simp only [flipBallots, totalMargin, ih]
      ring

/-- Monotonicity: raising a single voter's preference never decreases the margin. -/
theorem margin_monotone_head (b : VoterBallot) (v' : ℝ) (rest : List VoterBallot)
    (hv : b.v ≤ v') :
    totalMargin (b :: rest) ≤ totalMargin (⟨b.w, v', b.hw⟩ :: rest) := by
  simp only [totalMargin]
  have hmul : b.w * b.v ≤ b.w * v' := mul_le_mul_of_nonneg_left hv b.hw
  linarith

/-- Helper: if every voter has `v > 0`, the total margin is non-negative. -/
private theorem margin_nonneg_of_pos (bs : List VoterBallot)
    (hall : ∀ b ∈ bs, 0 < b.v) : 0 ≤ totalMargin bs := by
  induction bs with
  | nil => simp [totalMargin]
  | cons b rest ih =>
      have hbv : 0 < b.v := hall b (by simp)
      have hrest : ∀ x ∈ rest, 0 < x.v := fun x hx => hall x (by simp [hx])
      simp only [totalMargin]
      linarith [mul_nonneg b.hw (le_of_lt hbv), ih hrest]

/-- Unanimity (Pareto efficiency): if every voter prefers A (`v > 0`) and
total weight is positive, then the social margin is strictly positive. -/
theorem margin_pareto (bs : List VoterBallot)
    (hall : ∀ b ∈ bs, 0 < b.v) (hW : 0 < totalWeight bs) :
    0 < totalMargin bs := by
  induction bs with
  | nil =>
      simp [totalWeight] at hW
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

/-- End-to-end social choice theorem: weighted majority rule simultaneously
satisfies neutrality and Pareto unanimity. -/
theorem majority_rule_e2e (bs : List VoterBallot)
    (hall : ∀ b ∈ bs, 0 < b.v) (hW : 0 < totalWeight bs) :
    totalMargin (flipBallots bs) = -totalMargin bs ∧ 0 < totalMargin bs := by
  exact ⟨margin_neutral bs, margin_pareto bs hall hW⟩

#print axioms majority_rule_e2e
#print axioms margin_monotone_head

end SocialChoice
