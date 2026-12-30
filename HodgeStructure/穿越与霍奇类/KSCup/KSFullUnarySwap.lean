import KSFullUnaryCycle

namespace KSUnary
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSKoszul
variable {M : Type} [AddCommGroup M]

def invert (u : Both M) : Both M := fun i j => twist i j (u j i)

theorem inverted {R : Type} [CommRing R] [Module R M] (u : Both M) (f g : R × R) :
    product f g (invert u) = invert (product g f u) := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [invert,twist,horizontal,product,D,Matrix.vecHead,Matrix.vecTail] <;> abel

theorem linearTwist (i j : Fin 4) (x y : M) :
    twist i j (x+y) = twist i j x + twist i j y := by
  unfold twist
  split <;> simp [add_comm]

theorem commuteTwist (i j : Fin 4) (F : Word → M) (w : Word) :
    signed i j (delta (length i j) (fun t => twist i j (F t)) w) =
      twist i j (signed j i (delta (length j i) F w)) := by
  rw [show length i j = length j i from Nat.add_comm _ _,
      signed,signed,add_comm (wt i) (wt j)]
  by_cases e : horizontal i * horizontal j % 2 = 0
  · simp only [twist,e,ite_true]
  have k : (fun t => twist i j (F t)) = -F := by
    funext t
    rw [twist,ite_eq_right e]
    rfl
  rw [k,deltaNeg,twist,ite_eq_right e]
  split <;> rfl

open KSDeck (Γ Sec Data V)
variable {A : Type} [AddCommGroup A] [Module ℂ A]
variable [FiniteDimensional ℂ A]

namespace Cochain
variable {U : Data A} {f g : KSDeck.R × KSDeck.R} (q : Cochain U g f)

def swap : Cochain U f g where
  atSlot i j s := twist i j (q.atSlot j i s)
  focus := by
    intro i j a b h
    rw [show length i j = length j i from Nat.add_comm _ _] at h
    exact congrArg (twist i j) (q.focus _ _ _ _ h)
  equivariance := by
    intro i j a s
    dsimp only
    rw [q.equivariance j i]
    unfold twist
    split
    · rfl
    rw [map_neg]
  closed := by
    intro s i j
    change product f g (invert (fun u v => q.atSlot u v s)) i j + _ = _
    rw [inverted,invert,commuteTwist,←linearTwist,q.closed]
    simp [twist]

theorem swappedTop (s : Word) : q.swap.atSlot 3 3 s = q.atSlot 3 3 s := rfl

end Cochain

open KSPlane (Cell)
open KSDeck (f g)
variable {N : Type} [AddCommGroup N] {E : Pair M} {F : Pair N} {U : Data A}
variable (C : Coupling E F (transport U) g f) (x : Arrow E) (y : Arrow F)

theorem reversedCycle :
    (KSPlane.nerve U).cech.Cycle (C.full x y).swap.row ∧
    ∀ m w, (C.full x y).swap.row 0 (m,w) 3 3 = C.W x.a y.a m := by
  refine ⟨Cochain.cycle _,fun m w => ?_⟩
  rw [Cochain.top,Cochain.swappedTop]
  have h := C.top x y (word w)
  rw [wordZero,Action.identity] at h
  exact congrFun h m

end
end KSUnary