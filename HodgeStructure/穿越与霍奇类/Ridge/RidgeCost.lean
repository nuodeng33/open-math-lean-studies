import RidgePolynomial

namespace Ridge
open Finset
noncomputable section
variable {V : Type*} {Q : Quad V} {n m r D : ℕ}

structure Input (Q : Quad V) (n m r D : ℕ) where
  f : V → ℚ → ℚ
  c : ℕ → ℤ
  hD : D ≠ 0
  hn : c n = (D:ℤ)*r
  read (x : V) : integralOn (f x) n
  identity (x : V) (t : ℚ) :
    (((D*n.factorial:ℕ):ℚ) * ((m^n:ℕ):ℚ)) * f x t =
    poly n (fun i => (c i : ℚ)) (Q.l x*t + Q.q x*(m*t^2))

theorem finite_data (C : Input Q n m r D) : Nonempty (Data Q n (m^n) r (D*n.factorial)) :=
  ⟨{
  f := C.f
  g := noise Q m n C.c
  u := fun x i => (C.c i : ℚ) * (Q.l x : ℚ)^i
  hD := mul_ne_zero C.hD (Nat.factorial_ne_zero n)
  read := C.read
  err := noise_int Q m n C.c
  key := by
    intro x
    funext t
    simp only [Pi.smul_apply,smul_eq_mul,Pi.add_apply,C.identity]
    rw [separate,read_top C.hn,noise]
  }⟩

theorem cost (C : Input Q n m r D)
    (smooth : ∀ p : ℕ, p.Prime → p ∣ m → smoothZero Q p)
    (full : ∀ p : ℕ, p.Prime → p ∣ m → primitive Q p) : m^n ∣ r :=
  (finite_data C).elim fun E => smooth_lower E smooth full

end
end Ridge
