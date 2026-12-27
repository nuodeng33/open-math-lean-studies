module

public import LogRank.ErrorPotential

/-! A global comparison controls both the area and the error
density of the selected rectangle. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Correlation

open Finset LogRank.Positive
variable {X Y : Type} [Fintype X] [Fintype Y] {f : X → Y → Bool}
    {b : Bool} {a d K p : ℕ} {S : Finset X} {T : Finset Y}

def floorRate (d : ℕ) : ℝ := (4*(d:ℝ))⁻¹

theorem Best.large [Nonempty X] [Nonempty Y] (h : Best f b (floorRate d) a S T)
    (ha : 0 < a) (hd : 0 < d) (hm : SparsePhase.SparseAt f b 1) :
    Fintype.card X*Fintype.card Y ≤ (4*d)^a*(S.card*T.card) ∧
      2*rate f b S T ≤ 1 := by
  have hp : 0 < (Fintype.card X:ℝ)*Fintype.card Y := by positivity
  have hh : rate f b univ univ ≤ 1/2 := by
    rw [rate,card_univ,card_univ,div_le_div_iff₀ hp (by norm_num)]
    unfold SparsePhase.SparseAt at hm
    simp only [mul_one] at hm
    rw [one_mul,mul_comm]
    exact_mod_cast hm
  have he : floorRate d ≤ 1/2 := by
    rw [floorRate,← one_div]
    have : (1:ℝ) ≤ d := by exact_mod_cast hd
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hz : 0 < floorRate d := by unfold floorRate; positivity
  have hu := h univ univ
  rw [card_univ,card_univ] at hu
  have hv := hu.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (le_max_of_le_left hz.le) (max_le he hh) a) (by positivity))
  constructor
  · have hk := (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hz.le (le_max_left _ _) a) hp.le).trans hv
    have hh' := hk.trans (mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (by norm_num) (by norm_num)))
    rw [floorRate,inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity),
      mul_comm _ ((4*(d:ℝ))^a)] at hh'
    exact_mod_cast hh'
  have hk : (S.card:ℝ)*T.card ≤ Fintype.card X*(Fintype.card Y:ℝ) :=
    by exact_mod_cast Nat.mul_le_mul (card_le_univ S) (card_le_univ T)
  have hr := le_of_mul_le_mul_left (hv.trans (mul_le_mul_of_nonneg_right
    hk (by positivity))) hp
  have hx := le_of_pow_le_pow_left₀ ha.ne' (by norm_num : (0:ℝ) ≤ 1/2) hr
  linarith only [(le_max_right _ _).trans hx]

end LogRank.Correlation
