import QCoverOutput
import QuadForceMain

namespace QCover.Data
variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
   (D : Data K V) {I : Type*} (g : I → D.Motion)

def asForm : QuadForce.Form K D.M where
  b := D.b
  ε := -1
  sq := by simp
  swap := D.swapped
  sep := D.separated

theorem passage (h : D.input g) :
    QuadForce.preserves D.asForm (fun r => D.red (g r)) ∧
    QuadForce.four D.asForm (fun r => D.red (g r)) :=
  ⟨fun r => D.isometry (g r), D.three g h⟩

theorem full [FiniteDimensional K V] [Nontrivial V] (h : D.input g)
    (fixed : QuadForce.fixed_part (fun r => D.red (g r)))
    (split : QuadForce.split (fun r => D.red (g r)))
    (L : Submodule K (Module.End K D.M))
    (stable : QuadForce.stable (fun r => D.red (g r)) L)
    (infinitesimal : ∀ A, A ∈ L → QuadForce.skew D.asForm A)
    (zero : (∀ A, A ∈ L → A = 0) → (Set.range (fun r => D.red (g r))).Finite) :
    ¬(Set.range (fun r => D.red (g r))).Finite ∧
    (∀ A : Module.End K D.M, (∀ r v, A (D.red (g r) v) = D.red (g r) (A v)) →
      ∃ t : K, ∀ v, A v = t • v) ∧
    (∀ A, A ∈ L ↔ ∀ x y, D.b (A x) y + D.b x (A y) = 0) := by
  have hM := D.hasVector
  obtain ⟨iso,four⟩ := D.passage g h
  exact QuadForce.four_forces D.asForm _ iso four split fixed L stable infinitesimal zero

end QCover.Data
