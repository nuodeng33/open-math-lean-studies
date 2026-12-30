import KSFullFivePairs

namespace KSFive
open KSLane KSPorts
open scoped Matrix Manifold ContDiff
noncomputable section

variable {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

variable {f g : A →+ B}

theorem pairNull (D : A →+ A) (E : Bool → B →+ B)
    (u : KSLane.null D (E false) f) (v : KSLane.null D (E true) g) :
    KSLane.null D (both E) (pair f g) := by
  obtain ⟨h,p⟩ := u
  obtain ⟨k,q⟩ := v
  refine ⟨pair h k,fun x => ?_⟩
  funext i
  cases i
  · exact p x
  exact q x

theorem lineNull (D : Bool → A →+ A) (E : B →+ B)
    (u : KSLane.null (D false) E f) (v : KSLane.null (D true) E g) :
    KSLane.null (both D) E (line f g) := by
  obtain ⟨h,p⟩ := u
  obtain ⟨k,q⟩ := v
  refine ⟨line h k,fun x => ?_⟩
  change f (x false)+g (x true) =
    E (h (x false)+k (x true)) + (h (D false (x false))+k (D true (x true)))
  rw [p,q,map_add]
  abel

theorem tableNull (D : Bool → A →+ A) (E : Bool → B →+ B)
    {F : Bool → Bool → A →+ B} (u : ∀ j i, KSLane.null (D i) (E j) (F j i)) :
    KSLane.null (both D) (both E) (table F) := by
  have a : table F =
      pair (line (F false false) (F false true)) (line (F true false) (F true true)) := by
    apply AddMonoidHom.ext
    intro x
    funext i
    cases i <;> rfl
  rw [a]
  exact pairNull _ _ (lineNull _ _ (u false false) (u false true))
    (lineNull _ _ (u true false) (u true true))
end
end KSFive