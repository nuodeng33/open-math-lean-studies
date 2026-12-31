import CubicRange

namespace CubicReturn

/-- The scalar estimates below apply to any pair of gauges with the displayed
    ideal inequalities. No finite-dimensional geometry is built into the definition. -/
structure Gauges (R : Type*) [Ring R] where
  op : R → ℝ
  nuc : R → ℝ
  op_nn : ∀ a, 0 ≤ op a
  nuc_nn : ∀ a, 0 ≤ nuc a
  op_one : op 1 ≤ 1
  nuc_zero : nuc 0 = 0
  op_mul : ∀ a b, op (a*b) ≤ op a * op b
  nuc_add : ∀ a b, nuc (a+b) ≤ nuc a + nuc b
  nuc_left : ∀ a b, nuc (a*b) ≤ op a * nuc b
  nuc_right : ∀ a b, nuc (a*b) ≤ nuc a * op b

namespace Gauges
variable {R : Type*} [Ring R] (g : Gauges R)

theorem opPower (x : R) (n : ℕ) : g.op (x^n) ≤ (g.op x)^n := by
  induction n with
  | zero => simpa only [pow_zero] using g.op_one
  | succ n ih =>
    rw [pow_succ,pow_succ]
    exact (g.op_mul ..).trans (mul_le_mul_of_nonneg_right ih (g.op_nn _))

theorem nucPower {x : R} {b : ℝ} (ho : g.op x ≤ b) (ht : g.nuc x ≤ b)
    {n : ℕ} (hn : 0 < n) : g.nuc (x^n) ≤ b^n := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [pow_succ,pow_succ]
  exact (g.nuc_left ..).trans (mul_le_mul
    ((g.opPower ..).trans (pow_le_pow_left₀ (g.op_nn _) ho _)) ht
    (g.nuc_nn _) (pow_nonneg ((g.op_nn _).trans ho) _))

theorem gapPower {x y : R} {u : ℝ} (hu : 0 ≤ u) (hx : g.op x ≤ 1 + u)
    (hy : g.op y ≤ 1) (hd : g.nuc (x-y) ≤ 2*u) (n : ℕ) :
    g.nuc (x^n - y^n) ≤ 2*((1+u)^n-1) := by
  induction n with
  | zero => simp [g.nuc_zero]
  | succ n ih =>
    have he : x^(n+1)-y^(n+1) = x^n*(x-y)+(x^n-y^n)*y := by
      rw [pow_succ,pow_succ,mul_sub,sub_mul]
      abel
    rw [he]
    have hl := (g.nuc_left (x^n) (x-y)).trans (mul_le_mul
      ((g.opPower ..).trans (pow_le_pow_left₀ (g.op_nn _) hx _)) hd
      (g.nuc_nn _) (pow_nonneg (show 0 ≤ 1+u by linarith) _))
    have hr := (g.nuc_right (x^n-y^n) y).trans (mul_le_mul_of_nonneg_left hy (g.nuc_nn _))
    exact (g.nuc_add _ _).trans (by rw [pow_succ]; linarith)

theorem splitPower {P B : R} (hp : P*P=P) (hl : P*B=0) (hr : B*P=0)
    {n : ℕ} (hn : 0<n) : (P+B)^n = P+B^n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n=0
    · simp [h]
    have he := ih (by omega)
    have h0 : B^n * P = 0 := by
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
      rw [pow_succ,mul_assoc,hr,mul_zero]
    rw [pow_succ,he,add_mul,mul_add,mul_add,hp,hl,h0,pow_succ]
    simp

end Gauges
end CubicReturn
