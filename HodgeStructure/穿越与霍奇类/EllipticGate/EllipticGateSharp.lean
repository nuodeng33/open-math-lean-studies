import EllipticGateUpper

open Set Filter Topology Module StructureCompetition SupportChoice
noncomputable section
namespace EllipticGate

variable {I F : Type} [Fintype I] [NormedAddCommGroup F] [NormedSpace ℂ F]

variable [FiniteDimensional ℂ F] [Nonempty I]

theorem sharp (u : F) (hu : ‖u‖ = 1) {j : ℕ} (hj : 1 ≤ j) :
    W off (rowSphere I F) j = radius (min j (Fintype.card I)) := by
  classical
  apply le_antisymm
  · obtain ⟨S,_,hs⟩ := Finset.exists_subset_card_eq
      (s := (Finset.univ : Finset I))
      (by simp :
        min j (Fintype.card I) ≤ (Finset.univ : Finset I).card)
    have hp : S.Nonempty := Finset.card_pos.mp
      (by rw [hs]; exact lt_min hj (Fintype.card_pos))
    have hh : S.card ≤ j := hs.le.trans (min_le_left _ _)
    refine (W_le_menuErr off sphere_compact (sphere_ne u hu) S hp hh).trans ?_
    apply (menuErr_le_iff off (sphere_ne u hu) S hp _ sphere_compact).mpr
    intro x hx
    obtain ⟨i,hi,hle⟩ := light S hp hx
    apply (Finset.inf'_le (f := fun i => strategyErr off i x) hi).trans
    rwa [exact_off,← hs]
  · apply le_csInf (W_set_nonempty _ _ hj)
    rintro _ ⟨S,hS,hs,rfl⟩
    obtain ⟨x,hx,he⟩ := equal_signal u hu S hS
    refine le_trans ?_ (menuPointErr_le_menuErr _ sphere_compact S hS hx)
    apply Finset.le_inf'
    intro i hi
    rw [he i hi]
    exact radius_anti (Finset.card_pos.mpr hS) (le_min hs (Finset.card_le_univ S))

end EllipticGate
