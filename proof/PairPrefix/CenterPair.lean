module

public import PairPrefix.Center
public import PairPrefix.Translate
public import PairPrefix.Tilt

/-! PAIR-CHARTS. Normalize both degree pairs simultaneously with no cap on intermediate products. -/
@[expose] public section
namespace MultiplicationBudget.PairPrefix
open Filter Topology Set ABCCommon Polynomial
noncomputable section

variable {p : Base} {P G D F H₀ L₀ f g h v : ℝ[X]} {A W Y : Space ℝ}
  {m n k : ℕ} {b c d e : ℝ}

def Supports (m n : ℕ) (R : ℝ[X] → ℝ[X] → Prop) := ∀ G D, R G D →
    G.natDegree ≤ m → D.natDegree ≤ n → G.coeff m ≠ 0 → D.coeff n ≠ 0 →
    R (normal m G) (normal n D)

theorem supportsB : Supports 20 12 Pair := by
  intro G D h eg ed hg hd
  have hm : Pair (unit 20 G) (unit 12 D) := scale_B _ _ h
  obtain ⟨g,deg⟩ := unit_top eg hg
  obtain ⟨d,ded⟩ := unit_top ed hd
  have he := sharedB hm g d deg ded
  rw [normal,normal,drift_eq (by decide) eg hg,drift_eq (by decide) ed hd]
  norm_num
  rw [he]
  exact move_B _ hm

theorem supportsC : Supports 24 8 Pair12 := by
  intro P D h ep ed hp hd
  have hm : Pair12 (unit 24 P) (unit 8 D) := scale_C _ _ h
  obtain ⟨g,deg⟩ := unit_top ep hp
  obtain ⟨d,ded⟩ := unit_top ed hd
  have he := sharedC hm g d deg ded
  rw [normal,normal,drift_eq (by decide) ep hp,drift_eq (by decide) ed hd]
  norm_num
  rw [he]
  exact move_C _ hm

end
end MultiplicationBudget.PairPrefix
