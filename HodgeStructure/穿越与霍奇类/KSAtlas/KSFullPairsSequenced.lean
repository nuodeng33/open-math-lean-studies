import KSFullPairsComposites

namespace KSPairs
open KSLane KSRidge
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V)
open KSBlock (defaultD)
variable {A A' B' C' : Type} [AddCommGroup A] [AddCommGroup A']
  [AddCommGroup B'] [AddCommGroup C']

variable {X Y Z : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup Z] [Module ℂ Z]
  (s t : Fin 6) (L : Diagram X Y Z)

def witnessed :=
  Diagram.maps s t L ∧
  (∀ p, tested r (fun _ => defaultD Y) (L.start p false) (L.start p true)) ∧
  (∀ i j, tested (left X i) (right s t Z j) (L.path i j false) (L.path i j true)) ∧
  (∀ p, tested (fun _ => defaultD Y) (last s t) (L.close p false) (L.close p true))

def live :=
  (∀ i, ¬boundary (r 0) (left X i 0) (L.a i 0)) ∧
  (∀ p i, ¬boundary (left X i 0) (defaultD Y) (L.b p i 0)) ∧
  (∀ p j, ¬boundary (defaultD Y) (right s t Z j 0) (L.c p j 0)) ∧
  (∀ j, ¬boundary (right s t Z j 0) (last s t 0) (L.d j 0))

omit [Module ℂ Y] in
theorem alive (h : witnessed s t L) : live s t L := by
  obtain ⟨⟨a,b,c,d⟩,p,_,q⟩ := h
  have m (j i : Bool) := both _ _ _ _ _ (a i 0) (b j i 0)
    (one (F:=L.start j) (p j) i)
  have n (j i : Bool) := both _ _ _ _ _ (c j i 0) (d i 0)
    (one (F:=L.close j) (q j) i)
  exact ⟨fun i => (m false i).1,fun u i => (m u i).2,
    fun u i => (n u i).1,fun i => (n false i).2⟩

end
end KSPairs