import KSFullChainPull

namespace KSTorus
open KSClifford KSFull KSEnergy Finset
open scoped Matrix
noncomputable section

def liftTwo (Z : KSClifford.Mat ℤ C) (A : M ℝ) : M ℝ :=
  R (Q Z) * A * (R (Q Z))ᵀ

theorem liftSkew (Z : KSClifford.Mat ℤ C) {A : M ℝ} (h : Aᵀ = -A) :
    (liftTwo Z A)ᵀ = -liftTwo Z A := by
  rw [liftTwo,Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_mul,h,
    neg_mul,mul_neg,Matrix.mul_assoc]

theorem liftType {Z : KSClifford.Mat ℤ C} {P U : M32} (i : Isogeny P U Z)
    {A : M ℝ} (h : turn U.J A = A) : turn P.J (liftTwo Z A) = liftTwo Z A := by
  have k : (R (Q Z))ᵀ * P.Jᵀ = U.Jᵀ * (R (Q Z))ᵀ := by
    rw [←Matrix.transpose_mul,←i.linear,Matrix.transpose_mul]
  rw [turn,liftTwo,←Matrix.mul_assoc,←Matrix.mul_assoc,←i.linear,Matrix.mul_assoc _ _ P.Jᵀ,
    k,←Matrix.mul_assoc,Matrix.mul_assoc (R (Q Z)),Matrix.mul_assoc (R (Q Z))]
  change R (Q Z) * turn U.J A * _ = _
  rw [h]

variable {L : T C → Type*} [∀ x, Fintype (L x)]
    (F : ∀ x, L x → M ℝ)

def curv (x : T C) := uSquare (F x)

def transported (Z : KSClifford.Mat ℤ C) (x : T C) (k : L (induce Z x)) :=
   liftTwo Z (F (induce Z x) k)

theorem readCurvature (Z : KSClifford.Mat ℤ C) (x : T C) (u v w t : C → ℝ) :
    read₄ (curv (L:=fun x => L (induce Z x)) (transported F Z) x) u v w t =
     read₄ (curv F (induce Z x)) (tangentLift Z u) (tangentLift Z v)
       (tangentLift Z w) (tangentLift Z t) := by
  have e (A : M ℝ) : read₄ (sq4 (liftTwo Z A)) u v w t =
      read₄ (sq4 A) (tangentLift Z u) (tangentLift Z v) (tangentLift Z w) (tangentLift Z t) := by
    rw [read₄_square,read₄_square]
    have t (u v : C → ℝ) : read₂ A (tangentLift Z u) (tangentLift Z v) = read₂ (liftTwo Z A) u v :=
      evaluate₂ _ _ _ _
    simp only [t]
  have k (G : L (induce Z x) → M ℝ) (a b c d : C → ℝ) :
      read₄ (uSquare G) a b c d = ∑ i, read₄ (sq4 (G i)) a b c d := by
    have r := read₄_sum (fun i => sq4 (G i)) (fun _ => 1) a b c d
    simp only [one_mul] at r
    exact r
  rw [curv,curv,k,k]
  exact sum_congr rfl fun _ _ => e _

theorem representPull (Z : KSClifford.Mat ℤ C) {s t : ℝ}
    (h : represents (curv F) s) (e : scales (R (Q Z)) t (zL ℝ)) :
    represents (curv (L:=fun x => L (induce Z x)) (transported F Z)) (s*t) := by
  obtain ⟨c,w,hw,hp,b⟩ := h
  refine ⟨?_,transferForm Z w,pullDiff Z hw,pullPeriodic Z hp,?_⟩
  · intro i j k l
    have ce (x : T C) := (onCoordinates
      (curv (L:=fun x => L (induce Z x)) (transported F Z) x) i j k l).symm
    simp only [readCurvature] at ce
    simp_rw [ce]
    simp only [read₄]
    refine continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
      continuous_finsetSum _ fun c' _ => continuous_finsetSum _ fun d _ => ?_
    exact continuous_const.mul ((c a b c' d).comp (induceContinuous Z))
  intro x v
  rw [chainValue Z hw,b,readCurvature,coordinates]
  have z := e (v 0) (v 1) (v 2) (v 3)
  change _ - s * read₄ (zL ℝ) ((R (Q Z))ᵀ *ᵥ (v 0)) ((R (Q Z))ᵀ *ᵥ (v 1))
      ((R (Q Z))ᵀ *ᵥ (v 2)) ((R (Q Z))ᵀ *ᵥ (v 3)) = _
  rw [z,mul_assoc]
  rfl

end
end KSTorus
