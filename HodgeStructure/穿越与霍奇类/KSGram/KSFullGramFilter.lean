import KSFullGramBase

namespace KSGram
open KSClifford Finset
open scoped Matrix
noncomputable section
variable {N : Type*} [Fintype N] [DecidableEq N]

def symplectic (A : Mat ℝ N) := Aᵀ = -A ∧ A*A = -1

def commute (P Q : Op N) := ∀ X, P (Q X) = Q (P X)

structure Average (P : Op N) (r : ℝ) : Prop where
  selfAdjoint : ∀ X Y, inner (P X) Y = inner X (P Y)
  skew : ∀ X, Xᵀ = -X → (P X)ᵀ = -P X
  square : ∀ X, P (P X) = r • P X

def plus (A : Mat ℝ N) (P : Op N) := P + (conjugate A).comp P

theorem plusApply (A : Mat ℝ N) (P : Op N) (X : Mat ℝ N) :
    plus A P X = P X + conjugate A (P X) := rfl

theorem commuteAnti {A B : Mat ℝ N} (h : A*B = -(B*A)) :
    commute (conjugate A) (conjugate B) := by
  intro x
  rw [compose,compose,h,dropSign]

theorem commuteOrdinary {A B : Mat ℝ N} (h : A*B = B*A) :
    commute (conjugate A) (conjugate B) := by
  intro x
  rw [compose,compose,h]

theorem commuteId (P : Op N) : commute P LinearMap.id := fun _ => rfl

theorem commuteMore {A : Mat ℝ N} {P Q : Op N} (h : commute Q P)
    (e : commute Q (conjugate A)) : commute Q (plus A P) := by
  intro X
  rw [plusApply,plusApply,map_add,e _,h _]

theorem identityAverage : Average (LinearMap.id : Op N) 1 :=
  ⟨fun _ _ => rfl,fun _ h => h,fun x => (one_smul ℝ x).symm⟩

theorem involution {A : Mat ℝ N} (h : symplectic A) (X : Mat ℝ N) :
    conjugate A (conjugate A X) = X := by
  rw [compose,h.2,dropSign,conIdentity]

theorem fixedPlus {A : Mat ℝ N} (h : symplectic A) (P : Op N) (X : Mat ℝ N) :
    conjugate A (plus A P X) = plus A P X := by
  rw [plusApply,map_add,involution h,add_comm]

theorem stillFixed {A B X : Mat ℝ N} {P : Op N} (h : conjugate B (P X) = P X)
    (e : commute (conjugate B) (conjugate A)) :
    conjugate B (plus A P X) = plus A P X := by
  rw [plusApply,map_add,e _,h]

theorem addAverage {A : Mat ℝ N} {P : Op N} {r : ℝ}
    (g : Average P r) (h : symplectic A) (e : commute (conjugate A) P) :
    Average (plus A P) (2*r) := by
  refine ⟨?_,?_,?_⟩
  · intro X Y
    have k (B C D : Mat ℝ N) : inner (B+C) D = inner B D + inner C D := by
      rw [innerComm,innerAdd,innerComm D B,innerComm D C]
    rw [plusApply,plusApply,k,innerAdd,g.selfAdjoint,conSymmetric A h.1,
       g.selfAdjoint,←e _]
  · intro X hx
    rw [plusApply,Matrix.transpose_add,g.skew _ hx,conSkew _ _ (g.skew _ hx),neg_add]
  intro X
  have k : P (plus A P X) = r • plus A P X := by
    rw [plusApply,map_add,←e _,g.square,map_smul,smul_add]
  rw [plusApply,k,map_smul,fixedPlus h,mul_smul,two_smul]

theorem reflect {P : Op N} {r : ℝ} (h : Average P r) (i j k l : N) :
    P (atom i j) k l = P (atom k l) i j := by
  have e := h.selfAdjoint (atom i j) (atom k l)
  rw [innerComm,innerAtom _ _ _ (h.skew _ (skewAtom _ _)),
      innerAtom _ _ _ (h.skew _ (skewAtom _ _))] at e
  exact mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) e

theorem covariance {P : Op N} {r : ℝ} (h : Average P r) (a b c d : N) :
    (∑ i, ∑ j, P (atom i j) a b * P (atom i j) c d) =
      (2*r) * P (atom c d) a b := by
  have e : (∑ i, ∑ j, P (atom i j) a b * P (atom i j) c d) =
      inner (P (atom a b)) (P (atom c d)) := by
    rw [innerApply]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [reflect h i j a b,reflect h i j c d]
  rw [e,h.selfAdjoint,h.square,innerScale,innerAtom _ _ _ (h.skew _ (skewAtom _ _))]
  ring

end
end KSGram
