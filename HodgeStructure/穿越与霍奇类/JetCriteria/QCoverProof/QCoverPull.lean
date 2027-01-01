import QCoverGrid

namespace QCover
namespace Data
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (D : Data K V)

noncomputable def carry {A B : Type*} [AddCommMonoid A] [AddCommMonoid B]
    [Module K A] [Module K B] (q : A →ₗ[K] B) :
    (D.M →ₗ[K] A) →ₗ[K] (V →ₗ[K] B) :=
  (LinearMap.compRight K (M:=V) q).comp (D.p.lcomp K A)

noncomputable def lift : (Test K D.M) →ₗ[K] (Test K V) :=
  D.carry (D.carry (D.carry (D.p.lcomp K K)))

theorem evaluate (F : Test K D.M) (x y z w : V) :
    D.lift F x y z w = F (D.p x) (D.p y) (D.p z) (D.p w) := rfl

variable {I : Type*} (g : I → D.Motion)

def input : Prop := ∀ F : Test K V,
    (∀ r u v z w, F ((g r).f u) ((g r).f v) ((g r).f z) ((g r).f w) = F u v z w) →
    (fun u v z w => F u v z w) ∈ Submodule.span K D.grid

/-- Pull any invariant four-linear test back to the whole space, then
restrict each geometric generator to the first multiplicity slot. -/
theorem three [CharZero K] (h : D.input g)
    (F : Test K D.M)
    (hf : ∀ r u v z w, F (D.red (g r) u) (D.red (g r) v)
           (D.red (g r) z) (D.red (g r) w) = F u v z w) :
    ∃ a b c : K, ∀ u v z w, F u v z w =
      a * D.b u v * D.b z w + b * D.b u z * D.b v w + c * D.b z v * D.b u w := by
  have H := h (D.lift F) (by
    intro r u v z w
    rw [D.evaluate,D.evaluate,D.equivP,D.equivP,D.equivP,D.equivP,hf])
  obtain ⟨a,b,c,E⟩ := D.compress H
  refine ⟨a,b,c,fun u v z w => ?_⟩
  simpa only [D.evaluate,D.sectionP] using E u v z w

end Data
end QCover
