import SymCostFrontier

namespace SymCost

/-- In 2*(d+1) dimensions each orientation has d+1 positions.
    The ledger groups equal orbital multiplicities in the full H¹ of the source.
    The imbalance condition records the scalar correction if there is no
    double orbit. -/
structure Ledger (d r D : ℕ) where
  M : ℕ
  N : ℕ
  T : ℕ
  size : 2*(d+1)*M + (d+1)*(2*d+1)*N + T ≤ D
  bound : 2*(d+1)*r ≤ 4*(d+1)*M + 4*(d+1)*d*N
  imbalance : N = 0 → ∃ z : ℤ,
    - (T : ℤ) ≤ (d : ℤ)*(2*z+(r : ℤ)) ∧ (d : ℤ)*(2*z+(r : ℤ)) ≤ T

def sizeCost (d r : ℕ) := 2*(d+1)*((r+1)/2) + d*(r%2)

variable {d r D : ℕ}

theorem ledger_width (s : Ledger d r D) :
    (r+1)/2 ≤ s.M+d*s.N := by
  have h : r ≤ 2*(s.M+d*s.N) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*(d+1) by omega)
    exact s.bound.trans (le_of_eq (by ring))
  omega

theorem signed_parity (d T r : ℕ) (z : ℤ)
    (lhs : - (T : ℤ) ≤ (d : ℤ)*(2*z+(r : ℤ)))
    (rhs : (d : ℤ)*(2*z+(r : ℤ)) ≤ T) : d*(r%2) ≤ T := by
  by_cases hr : r%2=0
  · simp [hr]
  rw [show r%2=1 by omega,mul_one]
  have ho : 2*z+(r : ℤ) ≤ -1 ∨ 1 ≤ 2*z+(r : ℤ) := by omega
  have dn : (0 : ℤ) ≤ d := Nat.cast_nonneg _
  rcases ho with h | h
  · have h₁ := mul_le_mul_of_nonneg_left h dn
    rw [mul_neg,mul_one] at h₁
    omega
  · have h₁ := mul_le_mul_of_nonneg_left h dn
    rw [mul_one] at h₁
    omega

theorem spare_cost (s : Ledger d r D) : d*(r%2) ≤ (d+1)*s.N+s.T := by
  by_cases h : s.N = 0
  · obtain ⟨z,hl,hu⟩ := s.imbalance h
    have h' := signed_parity d s.T r z hl hu
    omega
  · have hh := Nat.mul_le_mul_left (d+1) (show r%2 ≤ s.N by omega)
    rw [Nat.add_mul,Nat.one_mul] at hh
    omega

theorem ledger_bound (s : Ledger d r D) : sizeCost d r ≤ D := by
  calc
    _ ≤ 2*(d+1)*(s.M+d*s.N) + ((d+1)*s.N+s.T) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ (ledger_width s)) (spare_cost s)
    _ = 2*(d+1)*s.M + (d+1)*(2*d+1)*s.N+s.T := by ring
    _ ≤ D := s.size

theorem ledger_exact : Nonempty (Ledger d r D) ↔ sizeCost d r ≤ D := by
  refine ⟨fun h => h.elim ledger_bound,fun h => ?_⟩
  refine ⟨⟨(r+1)/2,0,d*(r%2),?_,?_,?_⟩⟩
  · simpa [sizeCost] using h
  · rw [mul_zero,add_zero,show 4*(d+1)*((r+1)/2)=2*(d+1)*(2*((r+1)/2)) by ring]
    exact Nat.mul_le_mul_left _ (by omega)
  · intro _
    refine ⟨-((r/2:ℕ) : ℤ),?_⟩
    have he : 2*(-((r/2:ℕ) : ℤ))+(r:ℤ)=((r%2:ℕ) : ℤ) := by omega
    rw [he,Nat.cast_mul]
    exact ⟨neg_le_self (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)),le_rfl⟩

theorem ten_dimension : Nonempty (Ledger 4 r D) ↔
    10*((r+1)/2)+4*(r%2) ≤ D := ledger_exact

/-- These are two separate feasibility tests, not a common realization. -/
theorem ten_minima_single {P : Finset (Fin 10)} {b k : ℕ} (hp : P.card = 5)
    (hb : 10 ≤ b) (hc : b ≤ 44) :
    (10*((r+1)/2)+4*(r%2) ≤ D ∧ r+8*((r+1)/2) ≤ k) ↔
       Nonempty (Ledger 4 r D) ∧ WeylWitness P b r k := by
  rw [ten_dimension,ten_single_exact hp hb hc]

/-- The two separate minima can fail to have a common realization. -/
theorem ten_minima_double {P : Finset (Fin 10)} {b k : ℕ} (hp : P.card = 5)
    (hb : 45 ≤ b) (hc : b ≤ 119) :
    (10*((r+1)/2)+4*(r%2) ≤ D ∧ RectCap.price r ≤ k) ↔
       Nonempty (Ledger 4 r D) ∧ WeylWitness P b r k := by
  rw [ten_dimension,ten_double_exact hp hb hc]

end SymCost
