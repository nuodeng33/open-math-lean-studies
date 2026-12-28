import OrbitZeroCones

/-! Sharp zero-additional-product maxima for the full affine orbits.
No downward closure of attainable degrees is assumed. -/

namespace MF25.OrbitZero
open Polynomial StructureCompetition.PrefixFamilies
open scoped Polynomial
noncomputable section

variable {r : ℕ}

theorem both_skips (h : (image (fun p => A p ∨ B p) r).Nonempty) :
    r ≠ 5 ∧ r ≠ 7 := by
  obtain ⟨_,p,hp,d,nz,_⟩ := h
  have ne : p.coeff r ≠ 0 := by rw [←d];exact leadingCoeff_ne_zero.mpr nz
  constructor
  · rintro rfl
    rcases hp with h|h
    · exact ne h.2.2.1
    exact ne h.2.2.1
  rintro rfl
  rcases hp with h|h
  · exact ne h.2.2.2
  apply ne
  rw [h.2.2.2,coeff_eq_zero_of_natDegree_lt (show p.natDegree < 8 by omega),
    coeff_eq_zero_of_natDegree_lt (show p.natDegree < 9 by omega),
    coeff_eq_zero_of_natDegree_lt (show p.natDegree < 10 by omega),sub_zero,add_zero]

theorem both_open_max :
    IsGreatest {r | (interior (image (fun p => A p ∨ B p) r)).Nonempty} 6 := by
  constructor
  · show (interior (image (fun p => A p ∨ B p) 6)).Nonempty
    rw [image_union]
    exact A_open_six.mono (interior_mono Set.subset_union_left)
  intro k hk
  have nz : (interior (image (fun p => A p ∨ B p) k)).Nonempty := hk
  by_contra! h
  have ne := (both_skips (nz.mono interior_subset)).2
  exact (both_thin (r:=k) (by omega)).no_open isOpen_interior nz interior_subset

theorem both_dense_max :
    IsGreatest {r | domain r ⊆ closure (image (fun p => A p ∨ B p) r)} 4 := by
  constructor
  · show domain 4 ⊆ closure (image (fun p => A p ∨ B p) 4)
    rw [image_union]
    exact quartic.trans (Set.subset_union_right.trans subset_closure)
  intro k hk
  have h : domain k ⊆ closure (image (fun p => A p ∨ B p) k) := hk
  obtain ⟨u,v⟩ := both_skips (closure_nonempty_iff.mp ((domain_nonempty k).mono h))
  have w : k ≠ 6 := by rintro rfl; exact both_six_miss h
  by_contra! larger
  exact (both_thin (r:=k) (by omega)).closure.no_open (domain_open k) (domain_nonempty k) h

theorem single_open_max :
    IsGreatest {r | (interior (image S r)).Nonempty} 8 := by
  refine ⟨S_open_eight,?_⟩
  intro k h
  by_contra! large
  exact (single_thin (r:=k) large).no_open isOpen_interior h interior_subset

theorem single_dense_max :
    IsGreatest {r | domain r ⊆ closure (image S r)} 7 := by
  refine ⟨septic.trans subset_closure,?_⟩
  intro k h
  have ne : k ≠ 8 := by rintro rfl;exact S_eight_miss h
  by_contra! large
  exact (single_thin (r:=k) (by omega)).closure.no_open (domain_open k) (domain_nonempty k) h

theorem orbit_zero_table :
    IsGreatest {r | (interior (image (fun p => A p ∨ B p) r)).Nonempty} 6 ∧
    IsGreatest {r | domain r ⊆ closure (image (fun p => A p ∨ B p) r)} 4 ∧
    (interior (image A 6)).Nonempty ∧ interior (closure (image B 6)) = ∅ ∧
    IsGreatest {r | (interior (image S r)).Nonempty} 8 ∧
    IsGreatest {r | domain r ⊆ closure (image S r)} 7 :=
  ⟨both_open_max,both_dense_max,A_open_six,B_six_nowhere,single_open_max,single_dense_max⟩

#print axioms both_skips
#print axioms both_open_max
#print axioms both_dense_max
#print axioms single_open_max
#print axioms single_dense_max
#print axioms orbit_zero_table

end
end MF25.OrbitZero
