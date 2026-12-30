import KSFinalThreeCoordinates

namespace KSFinal
noncomputable section
namespace Budget
open KSFull KSFinal.Actual KSFinal.Quartic Filter Topology

variable {d : ℚ}


variable {I : Type} {K : I → IntermediateField ℚ ℝ}

def FamilyData.six (F : FamilyData K d) : Prop :=
  ∀ z : QMat, (∀ i, intertwines ℝ d (F.x i) (F.y i) z) →
    ∀ i j : Fin 8, i∈short → j∈short → i≠j → basic d i j * z = z * basic d i j

theorem pair_control (i j : Fin 8) (h : i≠j) (z : QMat)
    (ha : action (basic d i j) (asArray (z*actual.χ)) = 0) :
    basic d i j * z = z * basic d i j := by
  have he : vDot ℝ d (axis ℝ i) (axis ℝ j)=0 := by
    rw [← dot_actual]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hi : k=i
    · subst k
      simp [axis,h]
    simp [axis,Pi.single_apply,hi]
  have hz : intertwines ℝ d (axis ℝ i) (axis ℝ j) z := by
    apply (pair_intertwines he z).mp
    rw [periodV,KSClifford.System.rotation,expand_axis,expand_axis,← map_mul]
    change linearAction (liftArray (asArray (z*actual.χ))) (base ℝ (basic d i j)) = 0
    rw [action_cast,ha]
    funext k
    simp [liftArray]
  rw [intertwines,periodV,KSClifford.System.rotation,expand_axis,expand_axis,
    ← map_mul,← map_mul,← map_mul] at hz
  exact base_injective ℝ hz

theorem Readings.six_detect (r : Readings (Bundle K)) (h : ℚ) (hg : r.good d h)
    (he : r.generated d h = rotationsOn d short) : (r.frames d h hg).six := by
  intro z hz i j hi hj hij
  let T := asArray (z*actual.χ)
  have hh (k) := (pair_intertwines ((r.frames d h hg).orthogonal k) z).mpr (hz k)
  have hm : r.generated d h ≤ LinearMap.ker (linearAction T) :=
    r.generated_le _ _ _ (stabilizer_closed T) (r.recover_reading h hg T hh)
  rw [he] at hm
  exact pair_control i j hij z (LinearMap.mem_ker.mp (hm (in_rot_on _ _ _ hi hj hij)))

theorem six_exists [Finite I] (K : I → IntermediateField ℚ ℝ)
    (hd : 0<d) (h : enough₃ (Bundle K)) : ∃ F : FamilyData K d, F.six := by
  have hi : Nonempty I := by
    by_contra! hn
    have ht := h inferInstance
    rw [Module.finrank_zero_of_subsingleton] at ht
    omega
  obtain ⟨r,hz,ha⟩ := three_readings h
  have hs := (r.six_small hd hz ha).filter_mono (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  have hh := (r.eventually_good d).filter_mono (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  obtain ⟨t,⟨ht,hg⟩,hp⟩ := ((hs.and hh).and self_mem_nhdsWithin).exists
  exact ⟨r.frames d t hg,r.six_detect t hg (ht (ne_of_gt hp))⟩

end Budget
end
end KSFinal
