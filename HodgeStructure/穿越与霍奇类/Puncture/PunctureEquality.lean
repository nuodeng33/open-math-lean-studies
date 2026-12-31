import PunctureRank
noncomputable section
namespace Puncture

open Module LinearMap

variable {K A D C J : Type*} [Field K]
  [AddCommGroup A] [Module K A] [AddCommGroup D] [Module K D]
  [AddCommGroup C] [Module K C] [AddCommGroup J] [Module K J]

variable {ν : A →ₗ[K] J} {j : D →ₗ[K] C} {δ : LinearMap.ker j →ₗ[K] J}

variable [Module.Finite K D]

theorem sharp_ranks (hj : j ≠ 0) (hi : Function.Injective ν) (h : Covers ν j δ)
    (hs : finrank K D = finrank K A + 1) :
    finrank K (LinearMap.range j) = 1 ∧
    finrank K (LinearMap.ker j) = finrank K A ∧
    finrank K (LinearMap.range δ) = finrank K A := by
  have a := positive_use hj
  have b := rank_bound hi h
  have c := δ.finrank_range_le
  have d := j.finrank_range_add_finrank_ker
  omega

theorem sharp_injective (hj : j ≠ 0) (hi : Function.Injective ν) (h : Covers ν j δ)
    (hs : finrank K D = finrank K A + 1) : Function.Injective δ := by
  obtain ⟨_,a,b⟩ := sharp_ranks hj hi h hs
  have hzero : finrank K (LinearMap.ker δ) = 0 := by
    have c := δ.finrank_range_add_finrank_ker
    omega
  exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hzero)

theorem sharp_range (hj : j ≠ 0) (hi : Function.Injective ν) (h : Covers ν j δ)
    (hs : finrank K D = finrank K A + 1) :
    LinearMap.range ν = LinearMap.range δ := by
  refine Submodule.eq_of_le_of_finrank_eq (ranges.mp h) ?_
  rw [LinearMap.finrank_range_of_inj hi,(sharp_ranks hj hi h hs).2.2]

theorem sharp_forward (hj : j ≠ 0) (hi : Function.Injective ν) (h : Covers ν j δ)
    (hs : finrank K D = finrank K A + 1) (x : A) : ∃! z, δ z = ν x := by
  obtain ⟨z,hz⟩ := h x
  exact ⟨z,hz,fun _ hw => sharp_injective hj hi h hs (hw.trans hz.symm)⟩

theorem sharp_backward (hj : j ≠ 0) (hi : Function.Injective ν) (h : Covers ν j δ)
    (hs : finrank K D = finrank K A + 1) (z : LinearMap.ker j) : ∃! x, ν x = δ z := by
  have ha : δ z ∈ LinearMap.range ν := by
    rw [sharp_range hj hi h hs]
    exact ⟨z,rfl⟩
  obtain ⟨x,hx⟩ := ha
  exact ⟨x,hx,fun _ hw => hi (hw.trans hx.symm)⟩

end Puncture
