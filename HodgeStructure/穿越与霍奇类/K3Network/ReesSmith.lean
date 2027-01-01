import ReesCut

namespace KSRees
open Matrix

variable {ι R : Type} [CommRing R] [Fintype ι] [DecidableEq ι]

def front (R : Type) [CommRing R] (h : ℕ) (u : ι → ℕ) :=
  diagonal (fun i => if u i ≤ h then (1:R) else 0)

def middle (w : R) (u : ι → ℕ) := diagonal (fun i => w^(u i))

def tail (w : R) (h : ℕ) (u : ι → ℕ) :=
  diagonal (fun i => if u i ≤ h then 0 else w^(u i-(h+1)))

def liftDiag (w : R) (h : ℕ) (u : ι → ℕ) :=
  diagonal (fun i => if u i ≤ h then w^(h-u i) else 0)

theorem front_sq (h : ℕ) (u : ι → ℕ) :
    front R h u * front R h u = front R h u := by
  rw [front,diagonal_mul_diagonal]
  congr 1
  funext i
  split <;> simp

theorem middle_tail (w : R) (h : ℕ) (u : ι → ℕ) :
    (1-front R h u)*middle w u = w^(h+1) • tail w h u := by
  rw [sub_mul,one_mul,front,middle,diagonal_mul_diagonal]
  ext i j
  by_cases e : i = j
  · subst j
    simp [tail]
    split
    · simp
    · rw [sub_zero,← pow_add, Nat.add_sub_of_le (by omega)]
  · simp [tail,e]

theorem middle_lift (w : R) (h : ℕ) (u : ι → ℕ) :
    middle w u * liftDiag w h u = w^h • front R h u := by
  rw [middle,liftDiag,front,diagonal_mul_diagonal]
  ext i j
  by_cases e : i = j
  · subst j
    simp only [Matrix.smul_apply,smul_eq_mul,diagonal_apply_eq]
    split
    · rw [mul_one,← pow_add, Nat.add_sub_of_le (by omega)]
    · simp
  · simp [e]

theorem smith (w : R) (h : ℕ) (u : ι → ℕ)
    (A P L T Q J : Matrix ι ι R)
    (ha : A=P * middle w u * T) (hl : L*P=1) (hq : T*Q=1)
    (he : A^2 = w^(2*h+1) • J)
    (hc : ∀ x : R, w^h*x=0 → ∃ y, x = w^(h+1)*y) :
    ∃ D : Matrix ι ι R, (A+w^(h+1) • D)^2=0 := by
  let B := P*front R h u*L
  have hp : B*B=B := by
    change P*front R h u*L*(P*front R h u*L)=_
    unfold B
    simp only [mul_assoc]
    rw [← mul_assoc L P,hl,one_mul,← mul_assoc (front R h u) (front R h u), front_sq]

  have hb : (1-B)*P = P*(1-front R h u) := by
    rw [sub_mul,one_mul,mul_sub,mul_one]
    unfold B
    rw [mul_assoc _ L P,hl,mul_one]
  have hb' : (1-B)*A = w^(h+1) • (P*tail w h u*T) := by
    rw [ha,← mul_assoc,← mul_assoc,hb,mul_assoc P,middle_tail,
      Matrix.mul_smul, Matrix.smul_mul]
  have hi : A*(Q * liftDiag w h u * L) = w^h • B := by
    rw [ha]
    unfold B
    simp only [mul_assoc]
    rw [← mul_assoc T Q,hq,one_mul,← mul_assoc (middle w u),middle_lift,
      Matrix.smul_mul,Matrix.mul_smul]
  exact smith_criterion w A B _ _ J h hp hb' hi he hc

end KSRees