import ParityHistPatch

noncomputable section
namespace MAIS.CoinLine.Parity.History
open Set Metric Finset
variable {ι : Type} {D : Dynamics ι} {n : ℕ} {r s : ℝ} {y : Plane}
  {w : Fin n → ι} {z : ListOf n}

open MeasureTheory
open scoped ENNReal Classical
variable [Fintype ι] {P : Guard ι} {T : Set ℝ}

def errRad (W : Patch D P T r) := ratioCost W.G W.C W.ξ * r

theorem errRad_nn (W : Patch D P T r) : 0 ≤ errRad W :=
  mul_nonneg (ratioCost_nn W.G W.ctrl) W.room.1.1

theorem cost_nn (W : Patch D P T r) : 0 ≤ Cost W.F W.H W.γ :=
  div_nonneg (mul_nonneg W.hf W.hh) (sub_pos.mpr W.hg').le

theorem volume_copy (W : Patch D P T r) (h : errRad W ≤ 1/2) (n : ℕ) :
    volume (every D P T r n) ≤ ENNReal.ofReal (1+errRad W) * mass n (copyCell D P r T) ∧
    mass n (copyCell D P r T) ≤ ENNReal.ofReal (1+2*errRad W) * volume (every D P T r n) := by
  rw [←sum_actual W.borel W.unique W.room W.ht]
  have hm (w : Fin n → ι) := cell_m W.borel W.room W.ht w
  have hm' (w : Fin n → ι) := copy_m W.good W.hk W.ctrl W.G W.borel W.room W.ht w
  unfold mass
  rw [Finset.mul_sum, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum (fun w _ => terminal_upper W.good W.hk W.ctrl W.G W.room.1.1
      (hm w) (fun _ h => h.1) (hm' w) (fun _ h => h.1) (copy_image W.good W.hk P w r T).subset),
    Finset.sum_le_sum (fun w _ => terminal_lower W.good W.hk W.ctrl W.G W.room.1.1 h
      (hm w) (fun _ h => h.1) (hm' w) (fun _ h => h.1) (copy_image W.good W.hk P w r T).symm.subset)⟩

theorem volume_ideal (W : Patch D P T r) (n : ℕ) :
    mass n (cell D P 0 T) = volume (survive D P T n) :=
  (sum_actual W.borel W.unique (room_zero W.room) W.ht n).trans
    (congrArg volume (every_zero W.good P T n))

theorem vol_survive (D : Dynamics ι) (P : Guard ι) (T : Set ℝ) (n : ℕ) :
    volume (survive D P T n) ≤ ENNReal.ofReal (volume.real D.box) * volume T := by
  have hh : survive D P T n ⊆ T ×ˢ D.box := by
    rintro v ⟨hv,w,hw,_⟩
    exact ⟨hv,(hw 0).2.2⟩
  have hbox : ENNReal.ofReal (volume.real D.box) = volume D.box :=
    ENNReal.ofReal_toReal D.compact.measure_lt_top.ne
  refine (measure_mono hh).trans_eq ?_
  rw [Measure.volume_eq_prod,Measure.prod_prod,hbox,mul_comm]

theorem volume_later (W : Patch D P T r) (n J : ℕ) (hj : J ≤ n) :
    mass n (stays D P r T J) ≤ Fintype.card (Fin J → ι) *
      (ENNReal.ofReal (W.b^J) * volume (survive D P T (n-J))) := by
  refine no_late_cost W.good W.hk W.ctrl W.G W.unique hj _ _ W.hb W.hcost ?_ ?_
  · intro w _
    exact (copy_m W.good W.hk W.ctrl W.G W.borel W.room W.ht w).inter
      (keep_m W.borel w 0 J)
  · intro w _ v hv
    exact ⟨hv.1.1,(copy_t W.good hv.1).2,hv.2⟩

theorem charge_algebra {A I Q V t e L : ℝ≥0∞}
    (h1 : A ≤ (1+e)*Q) (h2 : Q ≤ (1+2*e)*A) (h3 : Q ≤ I + L*t)
    (h4 : I ≤ Q + L*t) (he : 1+e ≤ 2) (hi : I ≤ V*t) :
    A ≤ I + ((2*e)*V+2*L)*t ∧ I ≤ A + ((2*e)*V+2*L)*t := by
  have ht : e ≤ 2*e := by simpa only [one_mul] using
    (mul_le_mul_right' (show (1:ℝ≥0∞) ≤ 2 by norm_num) e)
  have hl : L ≤ 2*L := by simpa only [one_mul] using
    (mul_le_mul_right' (show (1:ℝ≥0∞) ≤ 2 by norm_num) L)
  rw [add_mul,mul_assoc (2*e),mul_assoc 2 L]
  constructor
  · have h := h1.trans (mul_le_mul_left' h3 _)
    rw [mul_add,add_mul,one_mul,add_assoc] at h
    exact h.trans (add_le_add le_rfl (add_le_add (mul_le_mul' ht hi)
      (mul_le_mul_right' he _)))
  · rcases le_total I A with h|h
    · exact h.trans (le_add_of_nonneg_right bot_le)
    have hh := h4.trans (add_le_add h2 le_rfl)
    rw [add_mul,one_mul,add_assoc] at hh
    exact hh.trans (add_le_add le_rfl (add_le_add (mul_le_mul_left' (h.trans hi) _)
      (by rw [←mul_assoc]; exact mul_le_mul_right' hl _)))

end MAIS.CoinLine.Parity.History

