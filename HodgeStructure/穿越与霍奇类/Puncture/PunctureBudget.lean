import PunctureIncidence

noncomputable section
namespace Puncture
open Module

/-- One boundary may carry any finite set of irreducible components.
Only homologically trivial combinations are fed to the second map. -/
structure Boundary (K C J : Type*) [Field K] [AddCommGroup C] [Module K C]
    [AddCommGroup J] [Module K J] where
  I : Type
  index : Fintype I
  classes : (I → K) →ₗ[K] C
  obstruction : LinearMap.ker classes →ₗ[K] J
  active : classes ≠ 0

attribute [instance] Boundary.index

variable {K A C J : Type*} [Field K]
  [AddCommGroup A] [Module K A] [AddCommGroup C] [Module K C]
  [AddCommGroup J] [Module K J]
variable {ν : A →ₗ[K] J}

def charges (ν : A →ₗ[K] J) (ok : Boundary K C J → Prop) : Set ℕ :=
  {n | ∃ B, ok B ∧ Covers ν B.classes B.obstruction ∧ Fintype.card B.I = n}

theorem no_cheaper (hi : Function.Injective ν) (ok : Boundary K C J → Prop)
    (k : ℕ) (hk : k ∈ charges ν ok) : finrank K A + 1 ≤ k := by
  obtain ⟨B,_,h,rfl⟩ := hk
  exact component_lower B.active hi h

theorem difference_basis {B : Boundary K C J} {ι : Type*} {b : Basis ι K A}
    {col : Option ι → B.I → K}
    (hs : Shared ν B.classes B.obstruction b col) (hi : Function.Injective ν)
    (hc : Fintype.card B.I = finrank K A + 1) :
    (∀ a : A, ∃! z, B.obstruction z = ν a) ∧
    (∀ z : LinearMap.ker B.classes, ∃! a, ν a = B.obstruction z) := by
  apply shared_exact hi hs
  rw [Module.finrank_pi,hc]

theorem minimum (ok : Boundary K C J → Prop) (B : Boundary K C J)
    {ι : Type*} {b : Basis ι K A} {col : Option ι → B.I → K}
    (hb : ok B) (hs : Shared ν B.classes B.obstruction b col) (hi : Function.Injective ν)
    (hc : Fintype.card B.I = finrank K A + 1) :
    IsLeast (charges ν ok) (finrank K A + 1) :=
  ⟨⟨B,hb,shared_basis hs,hc⟩, fun k hk => no_cheaper hi ok k hk⟩

end Puncture
