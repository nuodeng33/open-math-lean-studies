import LoomCopies
namespace Sections
open Module Submodule
noncomputable section
variable {K : Type*} [Field K]
variable (e : Bool) (n : ℕ)

theorem copy_step (t s : ℕ) : hit (copies3 K e (n+1)) t s ↔
    ∃ i j u v, hit (mode K e) i j ∧ hit (copies3 K e n) u v ∧ i+u=t ∧ j+v=s :=
  (change_two _ _ (unfold3 K n) (unfold3 K n) (step3 e n) t s).trans
    (mix_law _ _ _ _)

theorem copy_bound {t s : ℕ} (h : hit (copies3 K e n) t s) : allowed e n t s := by
  induction n generalizing t s with
  | zero =>
    obtain ⟨T,S,_,rfl,rfl⟩ := h
    have hx := T.finrank_le
    have hy := S.finrank_le
    rw [copies3_size,Nat.mul_zero,Nat.le_zero] at hx hy
    rw [hx,hy]
    cases e <;> simp [allowed,debt]
  | succ n ih =>
    obtain ⟨i,j,u,v,h₁,h₂,rfl,rfl⟩ := (copy_step e n t s).mp h
    rw [add_comm n 1]
    exact rule_sum (line_rule h₁) (ih h₂)

theorem debt_le {i t : ℕ} (h : i ≤ t) :
    i + debt e i ≤ t + debt e t := by
  by_cases he : i=t
  · rw [he]
  by_cases he' : t=i+1
  · cases e <;> rw [he'] <;> simp [debt, Nat.mul_add,Nat.add_mod]
    · omega
    · split_ifs <;> omega
  cases e <;> simp [debt]
  · omega
  · split_ifs <;> omega

end
end Sections
