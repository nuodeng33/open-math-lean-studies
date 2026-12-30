import KSFullGramFactors

namespace KSGram
open KSFull NineTable
open scoped Matrix
noncomputable section

def rest : Fin 6 → Axis := ![3,4,5,6,7,8]

set_option maxHeartbeats 1600000
set_option maxRecDepth 3500

theorem squares : P 0 * P 0 = -1 ∧ P 1 * P 1 = -1 := by
  have q : ∀ x, applyAfter (pcol 0) (pcol 0) x = diag (-1) x := by decide +kernel
  have t : ∀ x, applyAfter (pcol 1) (pcol 1) x = diag (-1) x := by decide +kernel
  rw [P,P,signedComp,signedComp,funext q,funext t,signedDiag]
  simp

theorem cyclic : P 1 * P 0 = P 2 ∧ P 0 * P 1 = -(P 2) := by
  have q : ∀ x, applyAfter (pcol 1) (pcol 0) x = pcol 2 x := by decide +kernel
  have t : ∀ x, applyAfter (pcol 0) (pcol 1) x = applyAfter (diag (-1)) (pcol 2) x := by
    decide +kernel
  constructor
  · exact (signedComp _ _).trans (congrArg signedMat (funext q))
  unfold P
  rw [signedComp,funext t,←signedComp,signedDiag,neg_smul,one_smul,neg_mul,one_mul]

theorem centerCommutes : chi*P 0 = P 0*chi ∧ chi*P 1 = P 1*chi := by
  have q : ∀ x, applyAfter chiS (pcol 0) x = applyAfter (pcol 0) chiS x := by decide +kernel
  have t : ∀ x, applyAfter chiS (pcol 1) x = applyAfter (pcol 1) chiS x := by decide +kernel
  simp only [P,chi,signedComp,funext q,funext t, and_self]

theorem restCommutes (i : Fin 6) :
    P 0 * P (rest i) = P (rest i) * P 0 ∧ P 1 * P (rest i) = P (rest i) * P 1 := by
  have q : ∀ j x, applyAfter (pcol 0) (pcol (rest j)) x =
      applyAfter (pcol (rest j)) (pcol 0) x := by decide +kernel
  have t : ∀ j x, applyAfter (pcol 1) (pcol (rest j)) x =
      applyAfter (pcol (rest j)) (pcol 1) x := by decide +kernel
  simp only [P,signedComp,funext (q i),funext (t i), and_self]

def overR : KSFull.Mat →+* M ℝ := (base ℝ).comp rational
def A := (fibre ℝ).P 0
def B := (fibre ℝ).P 1
def D := (fibre ℝ).χ
def S (i : Fin 6) := (fibre ℝ).P (rest i)

theorem liftP (i : Axis) : (fibre ℝ).P i = overR (P i) := by
  rw [fibreP,actualP]
  rfl

theorem liftD : D = overR chi := rfl

theorem quat : Quaternion A B D := by
  have s (i : Axis) : ((fibre ℝ).P i)ᵀ = -(fibre ℝ).P i := (fibre ℝ).skewP i
  refine ⟨⟨s _,?_⟩,⟨s _,?_⟩,⟨(fibre ℝ).skew,?_⟩,?_,?_,?_⟩
  · rw [A,liftP,←map_mul,squares.1,map_neg,map_one]
  · rw [B,liftP,←map_mul,squares.2,map_neg,map_one]
  · rw [liftD,←map_mul,squareChi,map_neg,map_one]
  · rw [A,B,liftP,liftP,←map_mul,←map_mul,cyclic.1,cyclic.2,map_neg,neg_neg]
  · rw [A,liftP,liftD,←map_mul,←map_mul,centerCommutes.1]
  · rw [B,liftP,liftD,←map_mul,←map_mul,centerCommutes.2]

theorem thirdAxis : B*A = (fibre ℝ).P 2 := by
  rw [A,B,liftP,liftP,liftP,←map_mul,cyclic.1]

theorem turnsFixed (i : Fin 6) :
    (S i)ᵀ = -S i ∧ conjugate A (S i) = S i ∧ conjugate B (S i) = S i := by
  have k (X : M ℝ) (h : symplectic X) (e : X * S i = S i * X) :
      conjugate X (S i) = S i := by
    rw [conAct,h.1,e,mul_neg,Matrix.mul_assoc,h.2,mul_neg,mul_one,neg_neg]
  refine ⟨(fibre ℝ).skewP _,k A quat.a ?_,k B quat.b ?_⟩
  · rw [A,S,liftP,liftP,←map_mul,←map_mul,(restCommutes _).1]
  · rw [B,S,liftP,liftP,←map_mul,←map_mul,(restCommutes _).2]

end
end KSGram
