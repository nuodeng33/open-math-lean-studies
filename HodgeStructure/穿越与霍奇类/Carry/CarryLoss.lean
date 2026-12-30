import CarryRank

namespace Sections
open LinearMap Module Submodule
noncomputable section
variable {K V W H : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [AddCommGroup H] [Module K H]
    [FiniteDimensional K V] [FiniteDimensional K W] [FiniteDimensional K H]

omit [FiniteDimensional K V] [FiniteDimensional K W] [FiniteDimensional K H] in
theorem map_into (f : V →ₗ[K] W) (d : V →ₗ[K] H) (s : V →ₗ[K] V) (t : H →ₗ[K] H)
    (hs : ∀ v, f (s v)=0) (ht : ∀ v, t (d v)=d (s v)) :
    (LinearMap.range d).map t ≤ (LinearMap.ker f).map d := by
  rintro _ ⟨y,⟨x,rfl⟩,rfl⟩
  exact ⟨s x,hs x,(ht x).symm⟩

omit [FiniteDimensional K W] in
theorem bound (f : V →ₗ[K] W) (d : V →ₗ[K] H) (s : V →ₗ[K] V) (t : H →ₗ[K] H)
    (hf : Function.Surjective f) (hs : ∀ v, f (s v)=0) (ht : ∀ v, t (d v)=d (s v)) :
    finrank K W ≤ finrank K (lifts f d) + finrank K (LinearMap.ker t) := by
  have h₁ := lost f d hf
  have h₂ := map_rank t (LinearMap.range d)
  have h₃ := Submodule.finrank_mono (map_into f d s t hs ht)
  have h₄ := Submodule.finrank_mono (show LinearMap.range d ⊓ LinearMap.ker t ≤
    LinearMap.ker t from inf_le_right)
  omega

theorem pull_loss (f : V →ₗ[K] W) (N : Submodule K W) :
    finrank K V + finrank K N ≤ finrank K (N.comap f) + finrank K W := by
  have hm := (N.mkQ.comp f).finrank_range_add_finrank_ker
  have hp := (LinearMap.range (N.mkQ.comp f)).finrank_le
  have hq := N.finrank_quotient_add_finrank
  rw [LinearMap.ker_comp,N.ker_mkQ] at hm
  omega

end
end Sections
