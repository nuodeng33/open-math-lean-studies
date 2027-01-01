import JetLengthNil

namespace JetLength

variable {K B I J : Type} [Field K] [DecidableEq I] {v : J → B → I → K}

theorem observe_one (v : J → B → I → K) (a : B) : observe v 1 a ∅ = 1 := by
  change (vacuum : Faces B I K) a ∅ = 1
  simp [vacuum]

theorem observe_scalar (v : J → B → I → K) (a : B) (z : K) :
    observe v (algebraMap K (choice v) z) a ∅ = z := by
  rw [Algebra.algebraMap_eq_smul_one,map_smul]
  simp [observe_one]

theorem choice_nontrivial (v : J → B → I → K) (a : B) : Nontrivial (choice v) := by
  refine ⟨1,0,fun h => ?_⟩
  have hx := observe_one v a
  rw [h,map_zero] at hx
  exact zero_ne_one hx

theorem unit_off_zero [Fintype I] (x : choice v) (a : B)
    (ha : observe v x a ∅ ≠ 0) : IsUnit x := by
  let u := algebraMap K (choice v) (observe v x a ∅)
  have hu : IsUnit u := (isUnit_iff_ne_zero.mpr ha).map (algebraMap K (choice v))
  have he : observe v (x-u) a ∅ = 0 := by
    rw [map_sub (observe v) x u]
    simp [u,observe_scalar]
  have hc : Commute (x-u) u := (Algebra.commutes _ _).symm
  have hn : IsNilpotent (x-u) := ⟨_, nil_at_zero (x-u) a he⟩
  have ht := IsNilpotent.isUnit_add_right_of_commute (R := ↥(choice v)) hn hu hc
  exact (congrArg IsUnit (sub_add_cancel x u)).mp ht

theorem local_choice [Fintype I] (v : J → B → I → K) (a : B) :
    IsLocalRing (choice v) := by
  let _ : Nontrivial (choice v) := choice_nontrivial v a
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self (R := ↥(choice v)) fun x => ?_
  by_cases hx : observe v x a ∅ = 0
  · right
    apply unit_off_zero _ a
    rw [map_sub]
    simp [observe_one,hx]
  exact Or.inl (unit_off_zero x a hx)

end JetLength
