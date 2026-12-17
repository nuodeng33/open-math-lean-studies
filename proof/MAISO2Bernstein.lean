module

public import MAISO2Midpoint

@[expose] public section

/-! Expected payoffs of repeated binary observations. The recurrence
is implemented by a genuine Plan, not just evaluated algebraically. -/
open Set MeasureTheory Filter
open scoped BigOperators Classical Topology
namespace MAIS.O2.Scalar
noncomputable section
open MAIS.O2.Radius MAIS.O2.Sparse

variable {x y t a c δ B : ℝ}

def avgCount (p : ℝ) : ℕ → (ℕ → ℝ) → ℝ
  | 0,f => f 0
  | n+1,f => (1-p)*avgCount p n f + p*avgCount p n (fun k => f (k+1))

theorem avg_mono {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) (n : ℕ) {f g : ℕ → ℝ}
    (h : ∀ k ≤ n, f k ≤ g k) : avgCount p n f ≤ avgCount p n g := by
  induction n generalizing f g with
  | zero => exact h 0 le_rfl
  | succ n ih =>
    rw [avgCount,avgCount]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih (fun k hk => h k (by omega)))
      (sub_nonneg.mpr hp.2)) (mul_le_mul_of_nonneg_left (ih (fun k hk => h (k+1) (by omega))) hp.1)

theorem avg_shift {p q : ℝ} (hp : p ∈ Icc (0:ℝ) 1) (hq : q ∈ Icc (0:ℝ) 1)
    (hpq : p ≤ q) (n : ℕ) {f : ℕ → ℝ} (h : ∀ k < n, f k ≤ f (k+1)) :
    avgCount p n f ≤ avgCount q n f := by
  induction n generalizing f with
  | zero => exact le_rfl
  | succ n ih =>
    let g := fun k => f (k+1)
    have hs : avgCount q n f ≤ avgCount q n g := avg_mono hq n (fun k hk => h k (by omega))
    have hf := ih (f:=f) (fun k hk => h k (by omega))
    have hg := ih (f:=g) (fun k hk => h (k+1) (by omega))
    rw [avgCount,avgCount]
    apply le_trans (add_le_add (mul_le_mul_of_nonneg_left hf (sub_nonneg.mpr hp.2))
      (mul_le_mul_of_nonneg_left hg hp.1))
    change _ ≤ (1-q)*avgCount q n f+q*avgCount q n g
    linarith [mul_nonneg (sub_nonneg.mpr hpq) (sub_nonneg.mpr hs)]

theorem avg_mirror (p : ℝ) (n : ℕ) {f g : ℕ → ℝ}
    (h : ∀ k ≤ n, f k = -g (n-k)) :
    avgCount p n f = -avgCount (1-p) n g := by
  induction n generalizing f g with
  | zero => exact h 0 le_rfl
  | succ n ih =>
    have hl := ih (f:=f) (g:=fun k => g (k+1)) (fun k hk =>
      by simpa [show n+1-k=n-k+1 by omega] using h k (by omega))
    have hr := ih (f:=fun k => f (k+1)) (g:=g) (fun k hk => by simpa using h (k+1) (by omega))
    rw [avgCount,avgCount,hl,hr]
    ring

theorem avg_linear (p a b : ℝ) (n : ℕ) (f : ℕ → ℝ) :
    avgCount p n (fun k => a*f k+b) = a*avgCount p n f+b := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [avgCount,avgCount,ih,ih (fun k => f (k+1))]
    ring

theorem avg_bound {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) (n : ℕ)
    {f : ℕ → ℝ} {a : ℝ} (h : ∀ k ≤ n, f k ≤ a) : avgCount p n f ≤ a := by
  have he := avg_linear p 0 a n f
  simp only [zero_mul,zero_add] at he
  exact (avg_mono hp n (g:=fun _ => a) h).trans_eq he

theorem avg_polynomial (p : ℝ) (n : ℕ) (f : ℕ → ℝ) :
    avgCount p n f =
      ∑ k ∈ Finset.range (n+1), (n.choose k:ℝ)*p^k*(1-p)^(n-k)*f k := by
  induction n generalizing f with
  | zero => simp [avgCount]
  | succ n ih =>
    rw [avgCount,ih,ih,Finset.mul_sum,Finset.mul_sum]
    let term := fun (m k : ℕ) => (m.choose k:ℝ)*p^k*(1-p)^(m-k)*f k
    have hl : (∑ k ∈ Finset.range (n+1), (1-p)*((n.choose k:ℝ)*p^k*(1-p)^(n-k)*f k)) =
        ∑ k ∈ Finset.range (n+1+1), (1-p)*((n.choose k:ℝ)*p^k*(1-p)^(n-k)*f k) := by
      rw [Finset.sum_range_succ _ (n+1)]
      simp
    rw [hl,Finset.sum_range_succ' _ (n+1)]
    have he := Finset.sum_range_succ' (term (n+1)) (n+1)
    unfold term at he
    rw [he]
    rw [add_right_comm,←Finset.sum_add_distrib]
    congr 1
    · apply Finset.sum_congr rfl
      intro k hk
      have hh : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      by_cases h : k=n
      · subst k
        simp
        ring
      · rw [Nat.choose_succ_succ, Nat.cast_add, Nat.succ_sub_succ_eq_sub,
          show n-k=n-(k+1)+1 by omega,pow_succ,pow_succ]
        ring
    · simp [pow_succ]
      ring

#print axioms avg_polynomial

end
end MAIS.O2.Scalar
