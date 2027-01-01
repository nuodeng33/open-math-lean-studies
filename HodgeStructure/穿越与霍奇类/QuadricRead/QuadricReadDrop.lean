import QuadricReadConic

namespace QuadricRead

variable {f g : ℕ → ℕ} {P L u : ℕ}

def Drops (f : ℕ → ℕ) (u : ℕ) : Prop :=
  ∀ i, u ≤ i → f (i+1) ≤ f i - 1

theorem accum (h : ∀ i, g (i+1) ≤ g i + f i) (n : ℕ) :
    g n ≤ g 0 + mass f n := by
  induction n with
  | zero => simp [mass]
  | succ i ih =>
    rw [mass]; have := h i; omega

theorem zero_from (h : Drops f u) (b : f u ≤ P) {t : ℕ} (ht : u + P ≤ t) :
    f t = 0 := by
  have z : ∀ i, f (u+i) ≤ P-i := by
    intro i
    induction i with
    | zero => simpa using b
    | succ i ih =>
      have := h (u+i) (by omega)
      rw [← Nat.add_assoc]
      omega
  have := z (t-u)
  rw [show u+(t-u)=t by omega] at this
  omega

theorem front_bound (cap : ∀ i, f i ≤ P) (j : ℕ) :
    mass f j ≤ j*P := by
  induction j with
  | zero => simp [mass]
  | succ i ih => rw [mass,Nat.succ_mul]; have := cap i; omega

theorem corner_cost (h : Drops f u) (cap : ∀ i, f i ≤ P) {n : ℕ} (hn : u ≤ n) :
    2*mass f n + f n*(f n+1) ≤ 2*u*P + P*(P+1) := by
  induction n,hn using Nat.le_induction with
  | base =>
    have hx := Nat.mul_le_mul (cap u) (Nat.succ_le_succ (cap u))
    have hm := front_bound cap u
    nlinarith
  | succ i hi ih =>
    have hx := h i hi
    rw [mass]
    by_cases hz : f i = 0
    · have hh : f (i+1) = 0 := by omega
      simp only [hz,hh,zero_mul,add_zero] at ih ⊢
      exact ih
    · have hu := Nat.mul_le_mul (show f (i+1) ≤ f i-1 by omega)
        (show f (i+1)+1 ≤ f i by omega)
      have eq : (f i-1)*f i+f i=f i*f i := by
        have : (f i-1).succ=f i := by omega
        rw [← Nat.succ_mul,this]
      nlinarith

theorem all_cost (h : Drops f u) (cap : ∀ i, f i ≤ P) (n : ℕ) :
    2*mass f n ≤ 2*u*P + P*(P+1) := by
  rcases le_total n u with hn|hn
  · have hf := (front_bound cap n).trans (Nat.mul_le_mul_right P hn)
    nlinarith
  · exact (Nat.le_add_right _ _).trans (corner_cost h cap hn)

end QuadricRead
