import GaleThree

open MeasureTheory Set Filter
open scoped Classical
noncomputable section
namespace GaleCharge


open scoped Topology

theorem pick (p : C → Prop) (hp : ∀ᵐ t, p t) (z : C)
    (q : ℝ → Prop) (hq : ∀ᶠ (d : ℝ) in 𝓝[>] (0:ℝ), q d) :
    ∃ d : ℝ, q d ∧ p (z + (d : C)) ∧ p (z - (d : C)) := by
  obtain ⟨u,hu,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hq
  let S := ((↑) : ℝ → C) '' Ioo 0 u
  have ho : IsOpen S := QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  have ne : S.Nonempty := (Set.nonempty_Ioo.mpr hu).image _
  have hh : ∀ᵐ t : C, p (z + t) ∧ p (z - t) :=
    ((measurePreserving_add_left _ z).quasiMeasurePreserving.ae hp).and
      ((Measure.measurePreserving_sub_left _ z).quasiMeasurePreserving.ae hp)
  obtain ⟨t,⟨d,hd,rfl⟩,he⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (ho.measure_pos volume ne).ne' (ae_restrict_of_ae hh)
  exact ⟨d, hs hd, he⟩

def cut (x : C) (k : ℤ) : ℝ := if center x = 1/2 ∧ 0 < k then 1 else 0

theorem correct (x : C) (k : ℤ) (d : ℝ)
    (h : center x + (k : ℝ)*d - cut x k ∈ Ioc (-1/2 : ℝ) (-1/2+1)) :
    center (x + k • (d : C)) = center x + (k : ℝ)*d - cut x k := by
  have ht : (↑(cut x k) : C) = 0 := by
    unfold cut
    split
    · exact AddCircle.coe_period 1
    · rfl
  have h1 : (↑(center x + (k : ℝ)*d - cut x k) : C) = x + k • (d : C) := by
    rw [AddCircle.coe_sub, ht, sub_zero, AddCircle.coe_add, coe_center,
      ← zsmul_eq_mul, AddCircle.coe_zsmul]
  rw [← h1]
  exact congrArg Subtype.val (AddCircle.equivIoc_coe_eq h)

theorem one_side (x : C) (k : ℤ) :
    ∀ᶠ (d : ℝ) in 𝓝[>] (0:ℝ),
      center (x + k • (d : C)) = center x + (k : ℝ)*d - cut x k := by
  have ht : Tendsto (fun d : ℝ => (k : ℝ)*d) (𝓝[>] 0) (𝓝 0) := by
    have hh : Tendsto (fun d : ℝ => (k : ℝ)*d) (𝓝 (0:ℝ)) (𝓝 ((k:ℝ)*0)) :=
      (show Continuous (fun d : ℝ => (k : ℝ)*d) by fun_prop).continuousAt
    simpa using (hh.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ))))
  obtain ⟨ha,hb⟩ := center_bounds x
  by_cases hx : center x = 1/2
  · filter_upwards [ht.eventually (Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num)
        (show (0 : ℝ) < 1 by norm_num)), self_mem_nhdsWithin] with d hd hp
    apply correct
    change 0 < d at hp
    by_cases hk : 0 < k
    · have hpos : 0 < (k : ℝ)*d := mul_pos (by exact_mod_cast hk) hp
      rw [cut, ite_eq_left (And.intro hx hk)]
      constructor <;> linarith [hd.1, hd.2]
    · have hneg : (k : ℝ)*d ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
        (by exact_mod_cast (le_of_not_gt hk)) hp.le
      simp only [cut, hk, and_false, ite_false]
      constructor <;> linarith [hd.1,hd.2]
  · have hcd : (0 : ℝ) < 1/2 - center x := by linarith [lt_of_le_of_ne hb hx]
    filter_upwards [ht.eventually (Ioo_mem_nhds
      (show (-1/2 : ℝ) - center x < 0 by linarith) hcd)] with d hd
    apply correct
    simp only [cut,hx,false_and, ite_false]
    constructor <;> linarith [hd.1,hd.2]

end GaleCharge
