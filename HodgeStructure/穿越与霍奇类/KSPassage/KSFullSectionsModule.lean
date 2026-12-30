import KSFullSectionsRing

namespace KSSections
open Filter Topology KSRegular
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V)
open KSLevel (Hom Weight)
open scoped Classical
variable {M N P : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] [AddCommGroup P] [Module ℂ P]

variable {U W Y : Open} {S : Model M} {T : Model N}
  {A : Weight M} {B : Weight N} {i j : ℤ}

/-- Degree-i sections on an honest open set, over its holomorphic
function ring. Extension by zero is only read inside the open set. -/
def degree (U : Open) (S : Model M) (A : Weight M) (i : ℤ) :
    Submodule (ring U) (U → M) where
  carrier := {f | (∀ x, f x ∈ A i) ∧ ∀ z ∈ U, S.ok z (extend U f)}
  zero_mem' := by
    refine ⟨fun _ => Submodule.zero_mem _,?_⟩
    intro z p
    apply S.equal (S.constant _ 0)
    filter_upwards [U.isOpen.mem_nhds p] with y q
    exact (inside U 0 q).symm
  add_mem' := by
    intro f g a b
    refine ⟨fun x => Submodule.add_mem _ (a.1 x) (b.1 x),?_⟩
    intro z p
    apply S.equal (S.add (a.2 z p) (b.2 z p))
    filter_upwards [U.isOpen.mem_nhds p] with y q
    rw [Pi.add_apply,inside U _ q,inside U _ q,inside U _ q]
    rfl
  smul_mem' := by
    intro f g a
    refine ⟨fun x => Submodule.smul_mem _ (f.val x) (a.1 x),?_⟩
    intro z p
    apply S.equal (S.scale (f.property z p) (a.2 z p))
    filter_upwards [U.isOpen.mem_nhds p] with y q
    rw [inside U _ q,inside U _ q,inside U _ q]
    rfl

def restrict (h : U ≤ W) (f : degree W S A i) : degree U S A i :=
  ⟨fun x => f.val ⟨x.val,h x.property⟩,by
    refine ⟨fun x => f.property.1 _,?_⟩
    intro z p
    apply S.equal (f.property.2 z (h p))
    filter_upwards [U.isOpen.mem_nhds p] with y q
    rw [inside W _ (h q),inside U _ q]⟩

theorem identity (f : degree U S A i) : restrict le_rfl f = f := rfl

theorem composition (h : U ≤ W) (e : W ≤ Y) (f : degree Y S A i) :
    restrict h (restrict e f) = restrict (h.trans e) f := rfl

theorem linear (h : U ≤ W) (f : degree W S A i) (a : ring W) :
    restrict h (a • f) = restrictScalar h a • restrict h f := rfl

end
end KSSections