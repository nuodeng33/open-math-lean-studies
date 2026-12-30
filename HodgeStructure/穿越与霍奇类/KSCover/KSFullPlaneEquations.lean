import KSFullPlaneRecenter

namespace KSPlane
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSKoszul
open KSDeck (Γ V I Sec Data plane downstairs reg R X f g)
variable {A : Type} [AddCommGroup A] [Module ℂ A]
variable [FiniteDimensional ℂ A]
namespace Lift

def axis (m : Γ) (i : I) : R := KSDeck.pull (reset m) (shiftAnalytic (-m,0)) (X i)
def F (m : Γ) := (axis m 2,axis m 3)
def G (m : Γ) := (axis m 0,axis m 1)

theorem readAxis (m : Γ) (z : V) (i : I) : (axis m i).val z = reset m z i := rfl

theorem four (m : Γ) (z : V) :
    (F m).1.val z = 0 ∧ (F m).2.val z = 0 ∧
       (G m).1.val z = 0 ∧ (G m).2.val z = 0 ↔ plane (reset m z) := by
  change _ ∧ _ ∧ _ ∧ _ ↔ _ ∧ _ ∧ _ ∧ _
  exact ⟨fun h => ⟨h.2.2.1,h.2.2.2,h.1,h.2.1⟩,
    fun h => ⟨h.2.2.1,h.2.2.2,h.1,h.2.1⟩⟩

variable {T : KSDeck.System A} (M : Lift T)

theorem scales (m : Γ) (i : I) (s : Sec A) :
    M.place m (X i • s) = axis m i • M.place m s := by
  apply Subtype.ext
  funext z
  change M.U (m,0) (reset m z) (reset m z i • s.val (reset m z)) = _
  exact map_smul _ _ _

def chart (m : Γ) (u : Both (Sec A)) : Both (Sec A) := fun i j => M.place m (u i j)

theorem equation (m : Γ) (u : Both (Sec A)) :
    product (F m) (G m) (M.chart m u) = M.chart m (product f g u) := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [chart,product,D,f,g,F,G,Matrix.vecHead,
     Matrix.vecTail,M.scales]

theorem coface (p i : ℕ) (u : (grid A).Row p) (w : Γ × Cell (p+1))
    (j k : Fin 4) (z : V) :
    M.U (tag w.2 i) z
      (((M.chart w.1 ((nerve T.data).r p i u w)) j k).val z) =
      ((M.chart (reindex w i).1 (u (reindex w i))) j k).val (shift (tag w.2 i) z) :=
  M.actualFrame (tag w.2 i) w.1 z (u (reindex w i) j k)

theorem locus (k : Fin 6) (z : V) :
    KSDeck.planeMap k z ∈ KSDeck.surface k ↔ ∃! m,
      (F m).1.val z = 0 ∧ (F m).2.val z = 0 ∧
       (G m).1.val z = 0 ∧ (G m).2.val z = 0 := by
  simp only [four,one]

end Lift

end
end KSPlane