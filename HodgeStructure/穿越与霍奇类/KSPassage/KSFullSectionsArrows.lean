import KSFullSectionsGluing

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

structure Map (S : Model M) (T : Model N) (A : Weight M) (B : Weight N)
    (k : ℤ) (F : V → M →+ N) : Prop where
  regular : Morph S T F
  graded : ∀ z, Hom A B k (F z)

variable {k : ℤ} {F : V → M →+ N} (a : Map S T A B k F)

def send (U : Open) (i : ℤ) :
    degree U S A i →ₗ[ring U] degree U T B (i+k) where
  toFun f := ⟨fun x => F x.val (f.val x),by
    refine ⟨fun x => (a.graded x.val).degree i _ (f.property.1 x),?_⟩
    intro z p
    apply T.equal (a.regular.sends (f.property.2 z p))
    filter_upwards [U.isOpen.mem_nhds p] with y d
    rw [inside U _ d,inside U _ d]⟩
  map_add' u v := by
    apply Subtype.ext
    funext x
    exact map_add (F x.val) (u.val x) (v.val x)
  map_smul' r u := by
    apply Subtype.ext
    funext x
    exact a.regular.scales x.val (r.val x) (u.val x)

theorem natural (h : U ≤ W) (f : degree W S A i) :
    restrict h (send a W i f) = send a U i (restrict h f) := rfl

theorem value (f : degree U S A i) (x : U) :
    (send a U i f).val x = F x.val (f.val x) := rfl

end
end KSSections