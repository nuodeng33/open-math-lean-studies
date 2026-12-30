import KSFullCellVertical

namespace KSCell
open KSOperator KSUnary KSKoszul
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (Γ Data V Sec)
open KSPlane (grid Cell)
variable {A : Type} [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
variable {B : Type} [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
variable {C : Type} [AddCommGroup C] [Module ℂ C] [FiniteDimensional ℂ C]
variable {U : Data A} {W : Data B} {Z : Data C}

open KSSingle (coords)
variable {b : Bool} (s : Word) (m : Γ) (z : V)
variable {U₀ : Data (A →ₗ[ℂ] B)} {Q : Data (A →ₗ[ℂ] ℂ)}

theorem one (x : Arrow (pair U₀ b)) :
    let f := coords b z
    let a := letters x s m z
    let t := differential x s m z
    (∀ v, fromOne t v = fromOne a (parity (D f v))) ∧
    (∀ v, intoOne t v = D f (intoOne a v)) := by
  unfold differential
  rw [←coherence]
  exact ⟨fromOneD _ _,intoOneD _ _⟩

theorem source (x : Arrow (pair U b)) (g : ℂ × ℂ) :
    let f := coords b z
    let a := letters x s m z
    let t := differential x s m z
    (∀ v : Both ℂ, remove t v = D g (remove a v) +
      parity (remove a (wholeParity (product f g v)))) ∧
    (∀ v : Both ℂ, remain t v = D g (remain a v) +
      parity (remain a (wholeParity (product g f v)))) := by
  unfold differential
  rw [←coherence]
  exact ⟨removeD _ _ _,remainD _ _ _⟩

theorem target (x : Arrow (pair Q b)) (g : ℂ × ℂ) :
    let f := coords b z
    let a := letters x s m z
    let t := differential x s m z
    (∀ v, adjoin t v = product f g (adjoin a v) +
      wholeParity (adjoin a (parity (D g v)))) ∧
    (∀ v, addBack t v = product g f (addBack a v) +
      wholeParity (addBack a (parity (D g v)))) := by
  unfold differential
  rw [←coherence]
  exact ⟨adjoinD _ _ _,addBackD _ _ _⟩

end
end KSCell