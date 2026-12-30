import KSFullBlockTarget

namespace KSBlock
open KSKoszul KSSplice
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (Γ V)
open KSPlane (reset)
open KSSeed (Period)
open KSSingle (coords mark)
open KSLane (signed total)
variable {X Y Z A : Type} [AddCommGroup X] [Module ℂ X]
  [AddCommGroup Y] [Module ℂ Y] [AddCommGroup Z] [Module ℂ Z]
variable (z : V) (b : Bool)

open KSPlane (grid Lift)
open KSInflate (read)
variable [FiniteDimensional ℂ X] [FiniteDimensional ℂ Y]

open KSLane (matrix matrixTest matrixEqual)
variable {U : KSDeck.System (X →ₗ[ℂ] Y)}
  (T : Lift U) (P Q : (grid (X →ₗ[ℂ] Y)).Total)

def crossing := matrix (inner z b (data z T P))

theorem detectPair (h : KSReadout.through T b P Q) (k : Fin 6)
    (s : KSDeck.planeMap k z ∈ KSDeck.surface k) :
    ¬KSLane.null (total (oneD z b X)) (KSLane.product (oneD z (!b) Y)) (crossing z b T P) ∧
    ¬KSLane.null (total (oneD z b X)) (KSLane.product (oneD z (!b) Y)) (crossing z b T Q) := by
  obtain ⟨m,r,_⟩ := (KSPlane.one k z).mp s
  constructor
  · intro a
    have t := (matrixTest _ _ _).mp a (label b m) (label (!b) m)
    rw [oneD,oneD,←normal,←normal,inner,all] at t
    exact h.1.2 m _ r t
  intro a
  have t := (matrixTest _ _ _).mp a (label b m) (label (!b) m)
  rw [oneD,oneD,←normal,←normal,inner,all] at t
  exact h.2.1.2 m _ r t

theorem samePair (h : KSReadout.through T b P Q) :
    ∃ H : (grid (X →ₗ[ℂ] Y)).Total,
      (grid (X →ₗ[ℂ] Y)).hom 3 H ∧ (KSPlane.nerve U.data).cech.D H=P-Q ∧
      ∀ z, KSLane.between (total (oneD z b X)) (KSLane.product (oneD z (!b) Y))
        (crossing z b T P) (crossing z b T Q)
        (matrix (fun i j =>
          (cross (reset (joint b i j) z) b).realizes 4 (data z T H (joint b i j)))) := by
  obtain ⟨H,e,u,_,_,r⟩ := h.2.2
  refine ⟨H,e,u,fun z => matrixEqual _ _ _ _ _ ?_⟩
  intro i j
  have g := r (joint b i j) (reset (joint b i j) z)
  have d₀ : oneD z b X i = (KSShift.one X (coords b (reset (joint b i j) z))).D := by
    rw [oneD,normal,row]
  have d₁ : oneD z (!b) Y j = (KSShift.one Y (coords (!b) (reset (joint b i j) z))).D := by
    rw [oneD,normal,col]
  rw [d₀,d₁]
  exact g

end
end KSBlock