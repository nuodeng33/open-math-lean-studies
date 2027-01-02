module

public import LogRank.AurigaRates
public import LogRank.AurigaAlign

/-! Translate the two local weights to uniform diagonal frame bounds. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Auriga

open Real Finset Matrix Jet Compression Square Square.Fast Square.Fast.Brook
open scoped Classical
variable {I J L H D Z : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype H]
    [Fintype D] [Fintype Z]
    {d h n N : ℕ} {a t κ τ U V W : ℝ}

variable {X : Matrix I J ℝ} {b : ℕ}

def Control (side : I → Prop) (p ρ k : I → ℝ) : Prop :=
  ∀ a : ℝ, 0 < a → a ≤ 1 → ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧ B*C ≤ 2^16*a^2 ∧
    (∀ i, a ≤ k i → p i ^ 2 ≤ B) ∧
    ∀ o, side o → ρ o < a → 1 ≤ C * p o ^ 2

theorem input_bound (b N : ℕ) (hk : 0 < κ) (hm : κ^2 * Angle.mass X ≤ 1)
    (ha : 0 < a) (i : I) (hi : a ≤ weight t (AxisFlow.clock X b κ N i)) :
    sigma X i ^ 2 ≤ hiPrice b κ t a := by
  rw [sigma_sq,hiPrice]
  apply (AxisFlow.axis_upper b N hk hm i).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold AxisFlow.cutoff
  rw [Nat.mul_comm b,pow_mul]
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (input_rate ha hi) _) hk.le) _)

theorem output_bound (X : Matrix I J ℝ) (b : ℕ) (hk : 0 < κ)
    (ht : t ≤ bandTime (N+1)) (ha : a ≤ 1)
    (o : I) (ho : rate t (AxisFlow.clock X b κ N o) < a) :
    1 ≤ loPrice b κ t a * sigma X o ^ 2 := by
  let i := AxisFlow.clock X b κ N o
  obtain ⟨h₀,h₁⟩ := output_rate ha ho
  have hi : i ≤ N := by
    by_contra h
    exact h₀.not_ge (ht.trans (bandTime_mono (show N+1 ≤ i by omega)))
  have h := (AxisFlow.clock_le X b hk hi o).mp le_rfl
  have ha' : 0 < a := (rate_pos _ _).trans ho
  rw [sigma_sq,loPrice,mul_comm,← div_le_iff₀ (by positivity),one_div]
  refine le_trans ?_ h
  rw [AxisFlow.cutoff,Nat.mul_comm b,pow_mul]
  apply inv_anti₀ (by positivity)
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h₁ _) hk.le) _

theorem controls (hb : b = 1 ∨ b = 2) (hk : 0 < κ) (hm : κ^2 * Angle.mass X ≤ 1)
    (ht : t ≤ bandTime (N+1)) :
    Control (fun _ => True) (sigma X)
      (rate t ∘ AxisFlow.clock X b κ N) (weight t ∘ AxisFlow.clock X b κ N) :=
  fun a ha h => ⟨_,_,hi_nn b κ t a,lo_nn b κ t a,couple hb hk ha h t,
    input_bound b N hk hm ha,fun o _ => output_bound X b hk ht h o⟩

end LogRank.Auriga
