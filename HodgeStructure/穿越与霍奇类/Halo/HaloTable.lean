import HaloResidue
namespace Sections
open Module Submodule
noncomputable section
variable {k : Type*} [Field k] {A : Type*} [CommRing A] [Algebra k A]
namespace Mirror

variable {ι : Type} (z : Aug k A)
theorem hidden (f : (ι → A) →ₗ[A] A) (hp : LocalArity.pin (LinearMap.ker f) (nils z)) :
    lifts (reduce z ι) (f.restrictScalars k) = ⊥ := by
  apply (Submodule.eq_bot_iff _).mpr
  rintro _ ⟨x,hx,rfl⟩
  exact funext fun i => (central_zero z _).mp (hp x hx i)

theorem deep (f : (ι → A) →ₗ[A] A) :
    ((nils z) • LinearMap.range f).restrictScalars k ≤
     (LinearMap.ker (reduce z ι)).map (f.restrictScalars k) := by
  have h0 : nils z • (⊤ : Submodule A (ι → A)) ≤
      (Submodule.pi Set.univ fun _ => nils z) := by
    apply Submodule.smul_le.mpr
    intro a ha x _ i _
    exact (nils z).mul_mem_right (x i) ha
  have h1 : (nils z • (⊤ : Submodule A (ι → A))).restrictScalars k ≤
      LinearMap.ker (reduce z ι) :=
    fun _ hx => funext fun i => (central_zero z _).mp (h0 hx i trivial)
  have h := Submodule.map_mono (f:=f.restrictScalars k) h1
  rw [←Submodule.restrictScalars_map,Submodule.map_smul'',Submodule.map_top] at h
  exact h

end Mirror
end
end Sections
