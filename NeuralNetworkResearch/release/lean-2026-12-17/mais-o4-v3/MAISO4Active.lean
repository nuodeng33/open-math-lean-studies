import MAISO4Stationary

/-! # A zero active residual implies exact reconstruction at a minimizer
Tie points are handled without an assumption about mass on the hinge.
The only competing case, a dead row, costs strictly more than its variance. -/
open MeasureTheory Set
open scoped BigOperators Classical Topology
namespace MAIS.O4.Rank
noncomputable section

open SparseUniform O4FirstCap
variable {n m : ℕ} {S c : ℝ}



def live (S : ℝ) (W : Net n m) (b : X m) (i : Fin m) :=
  ∫ x, (residue W b i x)^2 ∂inputLaw m S

def liveLoss (S : ℝ) (W : Net n m) (b : X m) := ∑ i, live S W b i

theorem active_sq (z x : ℝ) :
    (active z x)^2 = active z x * (z-x) := by
  unfold active
  split <;> ring

theorem live_int (W : Net n m) (b : X m) (i : Fin m) (hS : 0 ≤ S) (hu : S ≤ 1) :
    Integrable (fun x => (residue W b i x)^2) (inputLaw m S) := by
  simp only [residue,active_sq]
  exact residue_times hS hu W b i ((score_cont W b i).sub (continuous_apply i))

theorem zero_live_affine {W : Net n m} {b : X m} {i : Fin m}
    (hS : 0 ≤ S) (hu : S < 1) (h : live S W b i = 0) :
    ∀ x ∈ inside m, 0 < score W b i x → score W b i x = x i := by
  have hz := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _)
    (live_int W b i hS hu.le)).mp h
  let g := fun x => (relu (score W b i x) * (score W b i x - x i)) ^ 2
  have hgc : Continuous g := by
    have hs := score_cont W b i
    unfold g relu
    fun_prop
  have hg0 : (∫ x, g x ∂inputLaw m S) = 0 := by
    refine (integral_congr_ae ?_).trans (integral_zero (X m) ℝ)
    filter_upwards [hz] with x hx
    have he : residue W b i x = 0 := sq_eq_zero_iff.mp hx
    unfold g relu
    rcases lt_or_ge 0 (score W b i x) with hh|hh
    · rw [residue, active,if_pos hh] at he
      rw [he, mul_zero]; simp
    · rw [max_eq_left hh, zero_mul]; simp
  intro x hx hp
  have he := vanishing hS hu hgc (fun _ => sq_nonneg _) hg0 x hx
  unfold g relu at he
  rw [max_eq_right hp.le,sq_eq_zero_iff,mul_eq_zero] at he
  exact sub_eq_zero.mp (he.resolve_left hp.ne')

theorem positive_somewhere {W : Net n m} {b : X m} {i : Fin m}
    (hS : 0 ≤ S) (hu : S < 1) (hrow : row S W b i ≤ variance S) :
    ∃ x ∈ inside m, 0 < score W b i x := by
  by_contra! he
  have hs : closure (inside m) ⊆ {x | score W b i x ≤ 0} :=
    closure_minimal (fun x hx => he x hx) (isClosed_le (score_cont W b i) continuous_const)
  simp only [inside,closure_pi_set, closure_Ioo (zero_ne_one : (0:ℝ) ≠ 1)] at hs
  have hr : row S W b i = (1-S)/3 := by
    have ha : row S W b i = ∫ x, (x i)^2 ∂inputLaw m S := by
      refine integral_congr_ae ?_
      filter_upwards [inputLaw_ae_unit m hS hu.le] with x hx
      have hn : score W b i x ≤ 0 := hs (show x ∈ closedBox m from fun j _ => ⟨hx.1 j,hx.2 j⟩)
      change (x i - relu (score W b i x))^2 = (x i)^2
      rw [relu,max_eq_left hn,sub_zero]
    rw [ha,marginal_integral hS hu.le i (f := fun y => y^2) (by fun_prop),
      integral_coordinateLaw hS hu.le (by fun_prop),integral_pow]
    ring
  rw [hr,variance] at hrow
  nlinarith [sq_pos_of_pos (sub_pos.mpr hu)]

theorem exact_of_zero_live {W : Net n m} {b : X m} {i : Fin m}
    (hS : 0 ≤ S) (hu : S < 1) (hrow : row S W b i ≤ variance S)
    (h : live S W b i = 0) : row S W b i = 0 := by
  obtain ⟨y,hy,hp⟩ := positive_somewhere hS hu hrow
  have he := zero_live_affine hS hu h
  have hc : Convex ℝ (inside m) := convex_pi fun _ _ => convex_Ioo _ _
  refine (row_zero_iff hS hu W b i).mpr (coefficient_recovery _ _ _ ?_)
  intro x hx
  have hx' : 0 < x i := (hx i trivial).1
  have hs : 0 < score W b i x := by
    by_contra! hn
    let f := fun v => score W b i v - v i/2
    have hf : Continuous f := by have := score_cont W b i; unfold f; fun_prop
    have hlo : f x ≤ 0 := by unfold f; linarith
    have hhi : 0 ≤ f y := by unfold f; linarith [he y hy hp]
    obtain ⟨z,hz,h0⟩ := hc.isPreconnected.intermediate_value hx hy hf.continuousOn
      (show (0 : ℝ) ∈ Icc (f x) (f y) from ⟨hlo,hhi⟩)
    have hz' : 0 < z i := (hz i trivial).1
    unfold f at h0
    linarith [he z hz (by linarith)]
  change (x i - relu (score W b i x))^2 = 0
  rw [relu,max_eq_right hs.le,he x hx hs,sub_self]; norm_num

theorem live_positive {W : Net n m} {b : X m} (hm : n < m) (hS : 0 ≤ S) (hu : S < 1)
    (h : optimum S 1 W b) : 0 < liveLoss S W b := by
  have hn (i : Fin m) : 0 ≤ live S W b i := integral_nonneg fun _ => sq_nonneg _
  by_contra! hzero
  have hall (i : Fin m) : row S W b i = 0 := by
    have hi : live S W b i ≤ liveLoss S W b :=
      Finset.single_le_sum (f := live S W b) (fun j _ => hn j) (Finset.mem_univ i)
    exact exact_of_zero_live hS hu (row_upper hS hu.le zero_le_one h i)
      (le_antisymm (hi.trans hzero) (hn i))
  have hid : W.transpose * W = 1 := by
    ext i j
    rw [((row_zero_iff hS hu W b i).mp (hall i)).2 j, Matrix.one_apply]
    by_cases he : i = j
    · subst j; rfl
    · simp [he,Ne.symm he]
  have hmn := (Matrix.rank_mul_le_right W.transpose W).trans W.rank_le_height
  rw [hid,Matrix.rank_one,Fintype.card_fin] at hmn
  exact (not_le_of_gt hm) hmn

#print axioms live_positive

end
end MAIS.O4.Rank
