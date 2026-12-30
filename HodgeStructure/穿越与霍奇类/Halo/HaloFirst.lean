import HaloAlgebra
namespace Sections
open Module Submodule
noncomputable section
variable {k : Type*} [Field k] {A : Type*} [CommRing A] [Algebra k A]
namespace Mirror

variable (k)
def gate (m : Ideal A) : Ideal (Mirror k A) where
  carrier := {x | piA x ∈ m}
  zero_mem' := by change piA 0 ∈ m; simp
  add_mem' := by
    intro x y hx hy
    change piA (x+y) ∈ m
    rw [map_add]; exact m.add_mem hx hy
  smul_mem' := by
    intro x y hy
    exact m.mul_mem_left (piA x) hy

variable {k}
def head (P : Ideal (Mirror k A)) : Ideal A where
  carrier := {a | ∃ x ∈ P, piA x=a}
  zero_mem' := ⟨0,P.zero_mem,map_zero piA⟩
  add_mem' := by
    rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨x+y,P.add_mem hx hy,map_add piA _ _⟩
  smul_mem' := by
    rintro a _ ⟨x,hx,rfl⟩
    exact ⟨upA a*x,P.mul_mem_left _ hx,rfl⟩

def fringe (P : Ideal (Mirror k A)) : Submodule k (Dual k A) :=
  (P.restrictScalars k).comap upD

theorem fringe_iff (P : Ideal (Mirror k A)) (f : Dual k A) :
    f ∈ fringe P ↔ upD f ∈ P := Iff.rfl

theorem head_has (m : Ideal A) : head (gate k m)=m := by
  ext x; constructor
  · rintro ⟨a,ha,rfl⟩; exact ha
  · intro hx; exact ⟨upA x,hx,rfl⟩

end Mirror
end
end Sections
