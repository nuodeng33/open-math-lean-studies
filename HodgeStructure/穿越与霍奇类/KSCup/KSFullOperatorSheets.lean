import KSFullOperatorInterchange

namespace KSOperator
open KSKoszul KSUnary
open scoped Matrix Manifold ContDiff
noncomputable section

variable {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

def sheet (p : ℕ) (x : Box A) : Box A := fun i => if p = horizontal i then x i else 0

def profile (n p : ℕ) (y : Box B) : Box B :=
  fun j => if n = p + horizontal j then y j else 0

def weave (W : A → B → C) (x : Box A) (y : ℕ → Box B) : Both C :=
  fun i j => twist i j (W (x i) (y (horizontal i) j))

omit [AddCommGroup A] in
theorem masked (W : A → B → C) (e : ∀ a, W a 0 = 0)
    (x : Box A) (y : ℕ → Box B) (n : ℕ) :
    mask n (weave W x y) = weave W x (fun p => profile n p (y p)) := by
  funext i j
  unfold mask weave length profile
  by_cases k : n = horizontal i + horizontal j
  · simp only [k,ite_true]
  simp only [ite_eq_right k,e]
  simp [twist]

theorem maskSwap (n : ℕ) (u : Both A) :
    mask n (invert u) = invert (mask n u) := by
  funext i j
  rw [mask,invert,invert,mask,length,length,add_comm (horizontal j)]
  split
  · rfl
  simp [twist]

theorem twice (u : Both A) : invert (invert u) = u := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [invert,twist,horizontal]

/-- Čech degrees p and q have vertical degrees 1-p and 1-q.
Koszul interchange, composing in the opposite order, and the common
choice of sign at p=q=0 leave exactly (-1)^q. -/
theorem interchange (p q : ℕ) :
    (p*(q+1) + (p+1)*(q+1) + 1) % 2 = q % 2 := by
  rw [add_mul,one_mul]
  omega

theorem parityAt (x : Box A) (j : Fin 4) :
    parity x j = if horizontal j % 2 = 0 then x j else -x j := by
  fin_cases j <;> rfl

end
end KSOperator