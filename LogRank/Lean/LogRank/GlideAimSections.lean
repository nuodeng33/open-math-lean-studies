module

public import LogRank.GlideAimGram

/-! A single exceptional set controls every direction from the prescribed synthesis operators. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.GlideAim

open Finset Real Matrix Jet Moment
open scoped Classical
variable {d a E f r t u k : ℕ}

open Sieve (Covered colRank charge cutScale)

variable {H L I J Z Y : Type} [Fintype H] [Fintype L] [Fintype I] [Fintype J] [Fintype Z]
    {F : Y → Matrix H J ℝ} {G : Y → Matrix H I ℝ} {B : Y → Matrix H L ℝ}
    {Q : Matrix Z (H × L) ℝ} {U V T : Finset Y}

/-- Independent dimensions for the left and right codes. -/
structure Budget (d E f u t k : ℕ) : Prop where
  base : MatchScale.Room d 0 u
  precision : t = u^(8*d)
  powers : Slalom.width d (E*(k+1)) ^ Slalom.depth d f ≤ t

theorem Room.budget (h : Room d E u t k) : Budget d E (E+E) u t k :=
  ⟨h.base,h.precision,h.powers⟩

theorem Budget.room (h : Budget d E f u t k) : MatchScale.Room d 0 t :=
  Frost.raise_base h.base ((Frost.power_ge h.base).trans_eq h.precision.symm)

theorem Budget.pos (h : Budget d E f u t k) : 0 < t := h.room.pos

theorem fee_gt (hR : Budget d E f u t k) (a : ℕ) : 1 < charge t d a := by
  apply one_lt_pow₀ _ (by omega)
  linarith only [hR.room.real]

theorem ceiling (hR : Budget d E f u t k) {x : ℝ}
    (hx : x ≤ ((t:ℝ)^(2*d+2*a+30))⁻¹) :
    2*(charge t d a*x)+2*(1+(t:ℝ)^(2*d+3)) ≤ (t:ℝ)^(2*d+4) := by
  have ht := hR.room.real
  have hp : 0 < (t:ℝ) := by exact_mod_cast hR.pos
  have hh : charge t d a * x ≤ (t:ℝ)^(2*d+3) := by
    have hx' := hx.trans_eq (one_div ((t:ℝ)^(2*d+2*a+30))).symm
    rw [charge, mul_comm, ← le_div_iff₀ (by positivity)]
    apply hx'.trans
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
    exact pow_le_pow_right₀ (by linarith only [ht]) (by omega)
  have h₁ : 1 ≤ (t:ℝ)^(2*d+3) := one_le_pow₀ (by linarith only [ht])
  rw [show 2*d+4=2*d+3+1 by omega,pow_succ' (t:ℝ) (2*d+3)]
  linarith only [hh,h₁,mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ (t:ℝ)^(2*d+3))]

theorem family_tail (hR : Budget d E f u t k)
    (h : Regular (charge t d a) (fun i => flat (G i)) U)
    (hgram : ∀ i, G i * (G i)ᵀ = F i * (F i)ᵀ)
    (hQ : Contractive Q) (hV : V ⊆ U)
    {v : V → H → ℝ} (hv : ∀ i : V, Covered (F i) t a (v i))
    {w : L → ℝ} (hw : w ⬝ᵥ w = 1)
    (hp : avg U (fun i => probe Q (G i) w) ≤ ((t:ℝ)^(2*d+2*a+30))⁻¹) :
    (∑ i : V, if 1/(t:ℝ)^(2*d+12) < test Q (tens (v i) w) then (1:ℝ) else 0) ≤
      U.card * exp (-(t:ℝ)^(2*d+3)) := by
  have ht : 0 < (t:ℝ) := by exact_mod_cast hR.pos
  have hk : 0 < charge t d a := zero_lt_one.trans (fee_gt hR _)
  have hc := (h.probe_controlled hk hQ hw).tail h.1 _ (ceiling hR hp)
  let g (i : Y) := if (t:ℝ)^(2*d+4) < charge t d a * probe Q (G i) w then (1:ℝ) else 0
  change avg U g ≤ exp (-(t:ℝ)^(2*d+3)) at hc
  have hu := mul_le_mul_of_nonneg_left hc (card_real h.1).le
  rw [avg_times h.1] at hu
  apply le_trans _ hu
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hV (fun i _ _ => by
    change 0 ≤ g i
    unfold g
    split <;> norm_num))
  rw [← sum_coe_sort V g]
  apply sum_le_sum
  intro i _
  unfold g
  split
  · rename_i hb
    have hx := hb.trans_le ((hv i).test_le Q w)
    rw [← same_probe hgram Q w i] at hx
    have hy : (t:ℝ)^(2*d+4) < charge t d a * probe Q (G i) w := by
      rw [div_lt_iff₀ (by positivity), mul_comm, ← mul_assoc, ← pow_add] at hx
      rw [charge,show 4*d+2*a+16=(2*d+4)+(2*d+12+2*a) by omega,pow_add _ (2*d+4) (2*d+12+2*a), mul_assoc]
      exact lt_mul_of_one_lt_right (by positivity) hx
    rw [ite_eq_left hy]
  split <;> norm_num

end LogRank.GlideAim
