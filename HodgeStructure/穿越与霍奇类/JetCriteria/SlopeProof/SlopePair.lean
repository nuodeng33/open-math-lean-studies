import SlopePack

namespace SlopePair

def repeatOp {A : Type*} (T : A → A) (a : A) : ℕ → A
  | 0 => a
  | n+1 => T (repeatOp T a n)

variable {A : Type*}

theorem shrink (T : A → A) (size : A → ℕ) (a : A) {q c : ℕ}
    (hq : 2 ≤ q) (one : ∀ z, q*size (T z) ≤ size z + q*c)
    (k : ℕ) :
    q^k * size (repeatOp T a k) ≤ size a + q^k*(2*c) := by
  induction k with
  | zero => simp [repeatOp]
  | succ n ih =>
    rw [repeatOp, Nat.pow_succ, Nat.mul_assoc]
    have step := Nat.mul_le_mul_left (q^n) (one (repeatOp T a n))
    rw [Nat.mul_add] at step
    have extra := Nat.mul_le_mul_left (q^n) (Nat.mul_le_mul_right c hq)
    rw [Nat.mul_assoc, show q*(2*c) = q*c+q*c by
        rw [Nat.two_mul, Nat.mul_add], Nat.mul_add]
    omega

theorem small (T : A → A) (size : A → ℕ) (a : A) {q c : ℕ}
    (hq : 2 ≤ q) (one : ∀ z, q*size (T z) ≤ size z + q*c)
    {k : ℕ} (hk : size a ≤ q^k) :
    size (repeatOp T a k) ≤ 1+2*c := by
  have h := shrink T size a hq one k
  have pos : 0 < q^k := Nat.pow_pos (by omega)
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [Nat.mul_add, Nat.mul_one]
  omega

/-- Restrict A to elements with nonzero projected self-pairing.
    The finite valuation v includes the fixed lower bound on a small ball. -/
theorem price (T : A → A) (size : A → ℕ) (v : A → ℤ) (a : A)
    {q c b p m h : ℕ}
    (hq : 2 ≤ q) (one : ∀ z, q*size (T z) ≤ size z + q*c)
    (ell : ∀ z, v (T z) = v z + 2*((b*p:ℕ):ℤ))
    (bounded : ∀ z, size z ≤ 1+2*c → 0 ≤ v z)
    (scaled : v a + 2*(m:ℤ) ≤ (h:ℤ))
    {k : ℕ} (hk : size a ≤ q^k) :
    m ≤ h + b*p*k := by
  have val (i : ℕ) : v (repeatOp T a i) = v a + 2*((b*p*i:ℕ):ℤ) := by
    induction i with
    | zero => simp [repeatOp]
    | succ i ih =>
      rw [repeatOp, ell, ih, Nat.mul_succ]
      omega
  have hb := bounded _ (small T size a hq one hk)
  rw [val] at hb
  omega

theorem geometric (T : A → A) (size : A → ℕ) (v : A → ℤ) (a : A)
    {q c b p m h l : ℕ}
    (hl : 1 ≤ l) (hq : 2 ≤ q) (ident : l^b = q)
    (one : ∀ z, q*size (T z) ≤ size z + q*c)
    (ell : ∀ z, v (T z) = v z + 2*((b*p:ℕ):ℤ))
    (bounded : ∀ z, size z ≤ 1+2*c → 0 ≤ v z)
    (scaled : v a + 2*(m:ℤ) ≤ (h:ℤ)) :
    l^m ≤ l^h * (q*(size a+1))^p := by
  have window (s : ℕ) : ∃ k, s ≤ q^k ∧ q^k ≤ q*(s+1) := by
    induction s with
    | zero => exact ⟨0, by simp, by simp; omega⟩
    | succ n ih =>
      obtain ⟨i,hi,hu⟩ := ih
      by_cases b : n < q^i
      · exact ⟨i,b,Nat.le_trans hu (Nat.mul_le_mul_left q (by omega))⟩
      have e : q^i=n := by omega
      have hpos := Nat.pow_pos (n:=i) (show 0 < q by omega)
      refine ⟨i+1,?_,?_⟩
      · rw [Nat.pow_succ,e]
        have := Nat.mul_le_mul_left n hq
        omega
      · rw [Nat.pow_succ, e, Nat.mul_comm n q]
        exact Nat.mul_le_mul_left q (by omega)
  obtain ⟨k,hk,hu⟩ := window (size a)
  have result := price T size v a hq one (b:=b) (p:=p) ell bounded scaled hk
  have power := Nat.pow_le_pow_right hl result
  rw [Nat.pow_add, show b*p*k=b*k*p by
      rw [Nat.mul_assoc, Nat.mul_comm p, ←Nat.mul_assoc],Nat.pow_mul,Nat.pow_mul,ident] at power
  exact Nat.le_trans power (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu _))

end SlopePair
