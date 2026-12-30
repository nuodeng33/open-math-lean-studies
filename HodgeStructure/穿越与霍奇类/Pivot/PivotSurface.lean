import PivotFiveTable

namespace Pivot

theorem fixed_surface {c v : ℤ} (h : v+10*c=0) (d : 10*v+92*c=8) :
    c= -1 ∧ v=10 ∧ 2*v+10*c=10 := by omega

theorem transferred {v c a : ℤ} (h : 5*v+10*c=0)
    (d : 50*v+50*c=125*10+16*a) : v= -2*c ∧ ∃ k : ℤ, c=1+2*k := by
  refine ⟨by omega,(c-1)/2,?_⟩
  omega

theorem parity_surface {v c a V C : ℤ} (e : V+10*C=0) (f : 10*V+92*C=8)
    (h : 5*v+10*c=0) (d : 50*v+50*c=125*(2*V+10*C)+16*a) :
    v= -2*c ∧ ∃ k : ℤ, c=1+2*k := by
  rw [(fixed_surface e f).2.2] at d
  exact transferred h d

theorem three_budgets (K ε b j : ℤ) (h :
    (K=2 ∧ ε=0 ∧ b=2 ∧ j=2) ∨
    (K=4 ∧ ε=1 ∧ b=1 ∧ j=24) ∨
    (K=4 ∧ ε=0 ∧ b=2 ∧ j=4)) :
    2*K+ε*K^2=b*j ∧ 2 ∣ K ∧ 2 ∣ j := by
  rcases h with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;> decide

end Pivot
