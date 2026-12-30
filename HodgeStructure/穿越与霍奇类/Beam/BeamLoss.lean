import BeamDim
namespace Sections
open Module Submodule
noncomputable section
variable (k : Type*) [Field k] {A : Type*} [CommRing A] [Algebra k A]
    {X Y : Type*} [AddCommGroup X] [Module A X] [Module k X] [IsScalarTower k A X]
    [AddCommGroup Y] [Module A Y] [Module k Y] [IsScalarTower k A Y]
    [FiniteDimensional k X]

theorem lose (m : Ideal A) (f : X →ₗ[A] Y) (P : Submodule A X) :
    need k m P ≤ need k m (P.map f) +
      need k m (P ⊓ LinearMap.ker f : Submodule A X) := by
  have h1 := separate k f P
  have h2 := separate k f (m • P)
  rw [Submodule.map_smul''] at h2
  have ht : m • (P ⊓ LinearMap.ker f : Submodule A X) ≤
      m • P ⊓ LinearMap.ker f := by
    apply le_inf
    · exact Submodule.smul_le.mpr fun _ ha _ hx => smul_mem_smul ha hx.1
    · exact Submodule.smul_le_right.trans inf_le_right
  have hh := inc k ht
  have hm := total k m P
  unfold need at *
  omega

theorem leave (m : Ideal A) (g : X →ₗ[A] Y) (P : Submodule A X)
    (hz : ∀ x ∈ P, g x=0 → x=0) :
    need k m (P.map g) = need k m P := by
  have h1 := separate k g P
  have h2 := separate k g (m • P)
  have h0 : ∀ U : Submodule A X, U ≤ P →
      dimK k (U ⊓ LinearMap.ker g : Submodule A X)=0 := by
    intro U hu
    have hb : U ⊓ LinearMap.ker g = ⊥ :=
      (Submodule.eq_bot_iff _).mpr fun _ hx => hz _ (hu hx.1) hx.2
    rw [hb]
    exact finrank_bot _ _
  rw [h0 P le_rfl] at h1
  rw [h0 _ smul_le_right,Submodule.map_smul''] at h2
  unfold need
  omega

end
end Sections
