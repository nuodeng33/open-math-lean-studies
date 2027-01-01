import PivotGateHidden

namespace PivotGate

open LinearMap

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {P : Module.End K V} {A : Submodule K V}

structure Mark (P : Module.End K V) (A : Submodule K V) : Prop where
  idem : P * P = P
  stable : ∀ v ∈ A, P v ∈ A

def Boundary (P : Module.End K V) (A : Submodule K V) (B : Module.End K V) : Prop :=
  ∃ L R : Module.End K V, B = L+R ∧ (∀ v, L v ∈ A) ∧ P*R = 0

theorem boundary_acts {B : Module.End K V} (hp : Mark P A) (hb : Boundary P A B) (v : V) :
    P (B v) ∈ A := by
  obtain ⟨L,R,rfl,hl,hr⟩ := hb
  rw [LinearMap.add_apply,map_add,← mul_apply_eq_comp P R,hr,LinearMap.zero_apply,add_zero]
  exact hp.stable (L v) (hl v)

theorem boundary_sub {B C : Module.End K V} (hp : Mark P A)
    (hb : Boundary P A (B-C)) (v : V) : P (B v) - P (C v) ∈ A := by
  simpa only [LinearMap.sub_apply,map_sub] using boundary_acts hp hb v

end PivotGate
