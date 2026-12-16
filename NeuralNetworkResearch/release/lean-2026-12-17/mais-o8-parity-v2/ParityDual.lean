import ParityCentral

/-! Bounds for the actual mixed-mask Jacobian in the product sup norm.
    Strict gate signs are frozen, zero gates are allowed either status. -/
noncomputable section
namespace MAIS.CoinLine.Parity.Frozen
open Mixed Chamber Finset Filter
open scoped Topology RealInnerProductSpace

variable {η : ℝ} (M : Finset Site) {S : State}
def pair (V W : State) := a V * a W + dot (u V) (u W)
def dir (U : Hidden) := ∑ i : Site, if i ∈ M then weight eps i * label i * g U i else 0

theorem coord_pair (V W : State) : ⟪coords 1 V,coords 1 W⟫ = pair V W := by
  rw [coords_inner,Fin.sum_univ_one]
  unfold pair a u dot dotRow
  ring

def Admits (U : Hidden) := ∀ i : Site, (if i ∈ M then g U i else 0) = max (g U i) 0

theorem mixed (h : a S = 0) (hm : Admits M (u S)) (V W : State) :
    pair (D η M S V) W = pair V W - limitQ η (u S)*a V*a W +
      η/2 * (a V * dir M (u W) + a W * dir M (u V)) := by
  rw [←coord_pair,D_eq,ContinuousLinearMap.add_apply,ContinuousLinearMap.id_apply,
    ContinuousLinearMap.sum_apply,map_add,map_sum,inner_add_left,sum_inner,coord_pair]
  suffices he : (∑ i : Site, ⟪coords 1 (B η M S i V),coords 1 W⟫) =
      η/2 * (a V * dir M (u W) + a W * dir M (u V)) - limitQ η (u S)*a V*a W by
    rw [he]
    ring
  unfold limitQ dir
  simp only [Finset.mul_sum,Finset.sum_mul,←sum_add_distrib,←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [form η M h,←hm i]
  split <;> ring

theorem dir_bound (U : Hidden) : |dir M U| ≤ 1655 * ‖U‖ := by
  unfold dir
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply le_trans (b:=∑ i : Site, weight eps i * (1655 * ‖U‖))
  · apply sum_le_sum
    intro i _
    have hw := weight_pos input.2.2.1 input.2.2.2.1.le i
    split
    · rw [abs_mul,abs_mul,abs_label,abs_of_pos hw,mul_one]
      exact mul_le_mul_of_nonneg_left (gate_bound U i) hw.le
    · rw [abs_zero]
      exact mul_nonneg hw.le (mul_nonneg (by norm_num) (norm_nonneg _))
  · rw [←sum_mul,total_weight (by decide : 0 < L),one_mul]

theorem dir_zero : dir M 0 = 0 := by
  simp [dir,g,gate]

def axis : State := fun _ => (1,0)
def lift (U : Hidden) : State := fun _ => (0,U)

theorem scalar_bound (h : a S = 0) (hm : Admits M (u S)) (he : 0 < η) (he' : η ≤ ηA)
    (hq : |limitQ η (u S)-1| ≤ 1/8) (V : State) (hv : |a V| ≤ ‖u V‖) :
    |a (D η M S V)| ≤ ‖u V‖/4 := by
  have hx := mixed (η:=η) M h hm V axis
  simp only [pair,show a axis = 1 by rfl,show u axis = 0 by rfl,dir_zero,dot,Prod.fst_zero,
    Prod.snd_zero,mul_zero,zero_add,add_zero,mul_one,one_mul] at hx
  rw [show a (D η M S V) = (1-limitQ η (u S))*a V + η/2 * dir M (u V) by linarith]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_pos (by positivity : 0 < η/2),abs_sub_comm]
  linarith [mul_le_mul hq hv (abs_nonneg _) (by norm_num),
    mul_le_mul_of_nonneg_left (dir_bound M (u V)) he.le,
    mul_le_mul_of_nonneg_right (tiny η he') (norm_nonneg (u V))]

theorem hidden_bound (h : a S = 0) (hm : Admits M (u S)) (he : 0 < η) (he' : η ≤ ηA)
    (V : State) (hv : |a V| ≤ ‖u V‖) :
    ‖u (D η M S V)-u V‖ ≤ ‖u V‖/8 := by
  let X := u (D η M S V)-u V
  have hx := mixed (η:=η) M h hm V (lift X)
  simp only [pair,show a (lift X) = 0 by rfl,show u (lift X) = X by rfl,
    mul_zero,zero_mul,zero_add,add_zero,sub_zero] at hx
  have heq : size X = η/2 * (a V * dir M X) := by
    rw [← (sub_eq_iff_eq_add'.mpr hx)]
    simp only [X,dot,size,Prod.fst_sub,Prod.snd_sub]
    ring
  have hy : ‖X‖^2 ≤ (‖u V‖/8) * ‖X‖ := by
    apply (size_ge X).trans
    rw [heq]
    apply (le_abs_self _).trans
    rw [abs_mul,abs_mul,abs_of_pos (by positivity : 0 < η/2)]
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul hv (dir_bound M X) (abs_nonneg _)
      (norm_nonneg _)) he.le
    linarith [mul_le_mul_of_nonneg_right (tiny η he') (mul_nonneg (norm_nonneg (u V)) (norm_nonneg X))]
  change ‖X‖ ≤ _
  nlinarith [norm_nonneg X,norm_nonneg (u V)]

end MAIS.CoinLine.Parity.Frozen
