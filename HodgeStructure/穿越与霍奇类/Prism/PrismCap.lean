import PrismData
namespace Sections
open Module Submodule
noncomputable section
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

variable [FiniteDimensional K V]

theorem bottom_rank (M : Submodule K (Tri V)) :
    finrank K (M.map along) + finrank K (M ⊓ LinearMap.ker along : Submodule K (Tri V)) =
        finrank K M := map_rank _ _

theorem low_cap (M : Submodule K (Tri V)) :
    finrank K (slice M ⊓ LinearMap.ker along : Submodule K (Tri V)) ≤ finrank K V := by
  let T := (slice M ⊓ LinearMap.ker along : Submodule K (Tri V))
  have h0 : (T ⊓ LinearMap.ker topUV : Submodule K (Tri V)) = ⊥ := by
    apply (Submodule.eq_bot_iff _).mpr
    rintro x ⟨⟨⟨_,ha⟩,hb⟩,hc⟩
    exact Prod.ext hb (Prod.ext ha hc)
  have h := map_rank topUV T
  rw [h0,finrank_bot,add_zero] at h
  exact h ▸ (T.map topUV).finrank_le

theorem extract_cap (M : Submodule K (Tri V)) :
    jNeed M ≤ finrank K V + finrank K (pure M) := by
  have h1 : finrank K (M.map across)+finrank K (slice M) = finrank K M :=
    map_rank _ _
  have h2 := bottom_rank (slice M)
  have h3 := Submodule.finrank_mono (show M.map across ≤ used M from le_sup_right)
  have h4 := low_cap M
  unfold jNeed pure
  omega

end
end Sections
