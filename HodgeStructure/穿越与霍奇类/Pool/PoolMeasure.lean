import PoolEllipsoid

open Matrix Module MeasureTheory Set Finset
namespace TestCost
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {d : ι → ℝ} {x : ι → ℝ}

variable [Nontrivial ι]

theorem still_open (hd : ∀ i, 0 ≤ d i) (hh : ∃ i, 0 < d i) :
    (region d \ Set.Icc (-1) 1).Nonempty := by
  obtain ⟨j,hj⟩ := hh
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ d Finset.univ_nonempty
  obtain ⟨k,hk⟩ := exists_ne i
  have hp : 0 < ∑ l, d l :=
    Finset.sum_pos' (fun l _ => hd l) ⟨j,mem_univ _,hj⟩
  have h2 : d i + d i ≤ ∑ l, d l := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    exact add_le_add le_rfl ((hi k (mem_univ k)).trans
      (Finset.single_le_sum (f := d) (fun l _ => hd l)
       (Finset.mem_erase.mpr ⟨hk,mem_univ k⟩)))
  refine ⟨Pi.single i (4/3),?_,?_⟩
  · change sumCost d _ < _
    simp [sumCost,Pi.single_apply,ite_pow,mul_ite]
    change d i * ((4:ℝ) / 3)^2 < ∑ l, d l
    linarith
  · intro h
    have hc := h.2 i
    norm_num at hc

theorem more_volume (hd : ∀ i, 0 ≤ d i) (hh : ∃ i, 0 < d i) :
    (2 : ENNReal) ^ finrank ℝ (ι → ℝ) < volume (region d) := by
  let U := region d \ Set.Icc (-1) 1
  have ho : IsOpen U := (isOpen_region d).sdiff isClosed_Icc
  have hU := ho.measure_pos volume (still_open hd hh)
  have hu : Disjoint (innerBox ι) U := by
    refine Set.disjoint_left.mpr fun a ha he => he.2 ?_
    have hs := Set.mem_univ_pi.mp ha
    exact ⟨fun i => (hs i).1.le, fun i => (hs i).2.le⟩
  have hb : volume (innerBox ι) = 2^finrank ℝ (ι → ℝ) := by
    unfold innerBox
    rw [Real.volume_pi_Ioo (a := fun _ => -1) (b := fun _ => 1),finrank_pi]
    norm_num
  have ht : innerBox ι ∪ U ⊆ region d := Set.union_subset (box_in hd hh) Set.sdiff_subset
  apply lt_of_lt_of_le _ (measure_mono ht)
  rw [measure_union hu ho.measurableSet,hb]
  exact ENNReal.lt_add_right (by finiteness) hU.ne'

end
end TestCost
