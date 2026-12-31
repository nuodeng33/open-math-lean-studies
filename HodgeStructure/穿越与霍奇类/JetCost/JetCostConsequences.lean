import JetCostTotals

namespace JetCost

variable {k D B : Type*} [Field k] [AddCommGroup D] [Module k D]
    [AddCommGroup B] [Module k B] [Module.Finite k B]
    (M : Presentation k D B)

theorem forbidden (p m : ℕ) (hp : 2 ≤ p) (hm : depth p ≤ m)
    (admissible : Prop)
    (curve : 0 < M.image → 2*p+2 ≤ m*p → 2*p+1 ≤ m*(p-1) →
      (∀ j, j < p → p+1-j ≤ m*(p-j)) →
      (∀ q j, 2 ≤ j → 2*p ≤ q → 2*p+1 < j+q) → admissible)
    (none : ¬ admissible) : M.parameter ≤ Module.finrank k B := by
  obtain ⟨⟨h,g⟩,j,q⟩ := curve_bounds p m hp hm
  apply rigid_cost
  exact Nat.eq_zero_of_not_pos fun pos => none (curve pos h g j q)

theorem budget_to_support (p m : ℕ) (hp : 2 ≤ p) (hm : depth p ≤ m)
    (admissible : Prop)
    (curve : 0 < M.image → 2*p+2 ≤ m*p → 2*p+1 ≤ m*(p-1) → admissible)
    (small : Module.finrank k B < M.parameter) : admissible :=
  curve (one_parameter M small) (two_orders p m hp hm).1 (two_orders p m hp hm).2

variable {ι : Type*} [DecidableEq ι]

theorem torsion_floor (p m : ℕ) (hp : 2 ≤ p) (hm : depth p ≤ m)
    (P : Prop) (no : ¬ P)
    (curve : 0 < M.image → 2*p+2 ≤ m*p → 2*p+1 ≤ m*(p-1) → P)
    (s t : Finset ι) (sub : t ⊆ s) (f : ι → ℕ) (floor cap h : ℕ)
    (low : ∀ i ∈ s, floor ≤ f i)
    (good : ∀ i ∈ s, i ∉ t → f i = floor)
    (bound : ∀ i ∈ s, f i ≤ cap) (small : t.card * cap + 1 < s.card)
    (ambient : s.card * h = M.parameter + 1)
    (split : Module.finrank k B = ∑ i ∈ s, f i) :
    ∀ i ∈ s, h ≤ f i := by
  apply fixed_bound s f t sub floor cap h low good bound small
  rw [ambient,← split]
  apply Nat.add_le_add_right
  exact forbidden M p m hp hm P (fun h e f _ _ => curve h e f) no

theorem weight_bound {I : Type*} (s : Finset I) (f : I → ℕ) (low high : ℕ)
    (lo : ∀ i ∈ s, low ≤ f i) (hi : ∀ i ∈ s, f i ≤ high) :
    s.card * low ≤ ∑ i ∈ s, f i ∧ ∑ i ∈ s, f i ≤ s.card * high :=
  ⟨sample_lower s f low lo, sample_upper s f high hi⟩

omit [DecidableEq ι] in
theorem uniform_four (d : ℕ) (s : Finset ι) (f : ι → ℕ)
    (h : s.card = d^4) (cap : ℕ)
    (lo : ∀ i ∈ s, 3^4 ≤ f i) (hi : ∀ i ∈ s, f i ≤ cap) :
    ∃ A : Matrix (Fin 4) (Fin 4) ℤ,
      A.transpose * A = (d : ℤ) • 1 ∧ A.det^2 = (d : ℤ)^4 ∧
      (3*d)^4 ≤ ∑ i ∈ s, f i ∧ ∑ i ∈ s, f i ≤ cap*d^4 := by
  obtain ⟨A,hA,hD⟩ := every_degree d
  refine ⟨A,hA,hD,?_⟩
  rw [mul_pow,Nat.mul_comm (3^4), Nat.mul_comm cap,← h]
  exact weight_bound s f _ _ lo hi

end JetCost
