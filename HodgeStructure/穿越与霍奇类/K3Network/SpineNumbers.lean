import SpineBound

namespace KSSpine

theorem numeric {a d e x y : Nat} (ha : Carrier a) (hc : (d,e) ∈ viable a)
    (hx : 0 < x) (hy : 0 < y) (hr : 2*a*d*e = x*(e*e) + y*(d*d)) :
    a = 19 ∧ d = 6 ∧ e = 186 ∧ x = 1 ∧ y = 217 := by
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have h : viable 5 = [] := by decide
    rw [h] at hc
    contradiction
  · have h : viable 7 = [] := by decide
    rw [h] at hc
    contradiction
  · have h : viable 9 = [] := by decide
    rw [h] at hc
    contradiction
  · have h : viable 11 = [(5,84), (6,70), (7,60)] := by decide
    rw [h] at hc
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hc
    rcases hc with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩ <;> omega
  · have h : viable 13 = [(6,93), (9,62)] := by decide
    rw [h] at hc
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hc
    rcases hc with ⟨rfl, rfl⟩|⟨rfl, rfl⟩ <;> omega
  · have h : viable 17 = [(6,151)] := by decide
    rw [h] at hc
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hc
    rcases hc with ⟨rfl, rfl⟩ <;> omega
  · have h : viable 19 = [(6,186), (9,124), (12,93), (18,62), (31,36)] := by decide
    rw [h] at hc
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hc
    rcases hc with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩ <;> omega
  · have h : viable 23 = [(6,268), (8,201), (12,134), (24,67)] := by decide
    rw [h] at hc
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hc
    rcases hc with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩ <;> omega

end KSSpine