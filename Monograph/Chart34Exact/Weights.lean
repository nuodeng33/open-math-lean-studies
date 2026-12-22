module

public import Chart34Exact.Leading
public import Extensions.Neighborhood

/-! Fixing exactly column 29 gives a genuine neighborhood of exact-degree outputs at the specified center. -/

@[expose] public section

namespace MultiplicationBudget.Chart.Exact34
open Polynomial Filter Topology
open scoped Matrix
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000


/-- The original point and the order of the 33 selected columns. -/
theorem input_data :
    point = ![3,4,5,8,3,6,8,8,5,2,5,7,5,8,1,7,5,6,4,2,1,6,5,4,2,6,2,6,4,5,6,1,6,5] ∧
    ∀ j, (active j).val =
      (![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,30,31,32,33]
        : Fin 33 → ℕ) j := by
  exact ⟨rfl,by decide +kernel⟩

theorem active_injective : Function.Injective active := by
  intro i j he
  unfold active at he
  split_ifs at he <;> simp only [Fin.mk.injEq] at he <;> omega

theorem active_iff (i : Fin 34) : (∃ j, active j=i) ↔ i≠29 := by
  constructor
  · rintro ⟨j,rfl⟩
    unfold active
    split <;> intro eq <;> have h := congrArg Fin.val eq <;> simp at h <;> omega
  intro h
  by_cases lt : i.val < 29
  · exact ⟨⟨i.val,by omega⟩,by rw [active,dite_eq_left lt]⟩
  refine ⟨⟨i.val-1,by omega⟩,?_⟩
  rw [active,dite_eq_right (by simp; omega)]
  exact Fin.ext (by simp; omega)

theorem center_weights (i : Fin 34) : param34 0 i = (point i:ℝ) := by
  change (point i:ℝ) + inputD i 0 = _
  rw [map_zero,add_zero]

theorem fixed_weight (v : R33) : param34 v 29=5 := by
  have he : inputD 29=0 := by
    unfold inputD
    apply Finset.sum_eq_zero
    intro j _
    exact ite_eq_right (fun eq => ((active_iff 29).mp ⟨j,eq.symm⟩) rfl)
  change (point 29:ℝ) + inputD 29 v = _
  rw [he,show point 29=5 by decide]
  simp

theorem active_weight (v : R33) (j : Fin 33) :
    param34 v (active j) = (point (active j):ℝ)+v j := by
  change (point (active j):ℝ)+inputD (active j) v = _
  rw [inputD,sum_apply,Finset.sum_eq_single j]
  · simp
  · intro k _ ne
    rw [ite_eq_right (fun he => ne (active_injective he).symm)]
    rfl
  · simp

theorem parameters_iff (w : Fin 34 → ℝ) : (∃ v, param34 v=w) ↔ w 29=5 := by
  constructor
  · rintro ⟨v,rfl⟩
    exact fixed_weight v
  intro h
  let v : R33 := fun j => w (active j)-(point (active j):ℝ)
  refine ⟨v,?_⟩
  funext i
  by_cases eq : i=29
  · subst i
    exact (fixed_weight v).trans h.symm
  obtain ⟨j,rfl⟩ := (active_iff i).mpr eq
  rw [active_weight]
  exact add_sub_cancel _ _

theorem center_leading : coeff34 0 (Fin.last 32)=5 := by
  rw [leading_coordinate,center_weights,show point 33=5 by decide]
  norm_num

theorem center_degree : (poly34 0).natDegree=32 := by
  apply le_antisymm (poly34_computed 0).2
  apply le_natDegree_of_ne_zero
  change coeff34 0 (Fin.last 32) ≠ 0
  rw [center_leading]
  norm_num

def exactImage : Set R33 :=
  {y | ∃ v : R33, coeff34 v=y ∧ param34 v 29=5 ∧ param34 v 33 ∈ Set.Ioo (4:ℝ) 6 ∧
    (poly34 v).natDegree=32 ∧ Computes (inputs ℝ) 6 (poly34 v)}

theorem centered_neighborhood : exactImage ∈ 𝓝 (coeff34 0) := by
  have hs : Set.Ioo (4:ℝ) 6 ∈ 𝓝 (coeff34 0 (Fin.last 32)) := by
    rw [center_leading]
    exact Ioo_mem_nhds (by norm_num) (by norm_num)
  have hc : Continuous (fun z : R33 => z (Fin.last 32)) := continuous_apply _
  have hf := hc.continuousAt.preimage_mem_nhds hs
  filter_upwards [coefficients34_interior,hf] with y hy h
  obtain ⟨v,rfl⟩ := hy
  change coeff34 v (Fin.last 32) ∈ Set.Ioo (4:ℝ) 6 at h
  have hn : coeff34 v (Fin.last 32) ≠ 0 := ne_of_gt (lt_trans (by norm_num) h.1)
  exact ⟨v,rfl,fixed_weight v,(leading_coordinate v) ▸ h,
    le_antisymm (poly34_computed v).2 (le_natDegree_of_ne_zero hn),(poly34_computed v).1⟩

theorem centered_ball :
    ∃ ε : ℝ, 0<ε ∧ Metric.ball (coeff34 0) ε ⊆ exactImage :=
  Metric.mem_nhds_iff.mp centered_neighborhood

/-- The target polynomial itself is computed, including its leading
coefficient. Higher-degree targets are excluded from this statement. -/
theorem local_coverage :
    ∃ ε : ℝ, 0<ε ∧ ∀ p : ℝ[X], p.natDegree≤32 →
      (∀ i : Fin 33, |p.coeff i.val - (poly34 0).coeff i.val|<ε) →
      p.natDegree=32 ∧ Computes (inputs ℝ) 6 p ∧
      ∃ w : Fin 34 → ℝ, w 29=5 ∧ w 33 ∈ Set.Ioo (4:ℝ) 6 ∧
        p=circuit (fun i => C (w i)) X := by
  obtain ⟨ε,he,hin⟩ := centered_ball
  refine ⟨ε,he,?_⟩
  intro p hp near
  let u : R33 := fun i => p.coeff i.val
  have hu : u∈Metric.ball (coeff34 0) ε := by
    rw [Metric.mem_ball,dist_pi_lt_iff he]
    intro i
    rw [Real.dist_eq]
    exact near i
  obtain ⟨v,hv,hfix,ht,hd,hp'⟩ := hin hu
  have eq : p=poly34 v := by
    ext n
    rcases le_or_gt n 32 with hn|hn
    · exact (congrFun hv ⟨n,by omega⟩).symm
    rw [coeff_eq_zero_of_natDegree_lt (hp.trans_lt hn),coeff_eq_zero_of_natDegree_lt (hd.trans_lt hn)]
  rw [eq]
  exact ⟨hd,hp',param34 v,hfix,ht,poly34_eq v⟩

end MultiplicationBudget.Chart.Exact34
