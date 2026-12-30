import LoomBasic
namespace Sections
open Module Submodule
noncomputable section
variable {K : Type*} [Field K]

def mode (K : Type*) [Field K] (e : Bool) := if e then alternating K else rectangle K

def debt (e : Bool) (i : ℕ) := if e then (if i%3=0 then 0 else 1) else (2*i)%3

def allowed (e : Bool) (n i j : ℕ) : Prop := i+j+debt e i ≤ 3*n

theorem line_rule {e : Bool} {i j : ℕ} (h : hit (mode K e) i j) :
    allowed e 1 i j := by
  obtain ⟨T,S,h,rfl,rfl⟩ := h
  have ht := T.finrank_le
  have hs := S.finrank_le
  rw [dim3] at ht hs
  unfold allowed debt
  by_cases t : T=⊥
  · rw [t,finrank_bot]
    split_ifs <;> omega
  by_cases s : S=⊥
  · rw [s,finrank_bot]
    split_ifs <;> omega
  cases e with
  | true =>
    have ha := small_side (K:=K) h t
    have hb := small_side (K:=K) (reverse_mute h) s
    simp only [ite_true]
    split <;> omega
  | false =>
    obtain ⟨x,hx,h0⟩ := (Submodule.ne_bot_iff _).mp t
    exact (s ((Submodule.eq_bot_iff _).mpr fun y hy => nondeg h0 y (h x hx y hy))).elim

theorem rule_sum {e : Bool} {m i j n a b : ℕ} (h : allowed e m i j)
    (g : allowed e n a b) : allowed e (m+n) (i+a) (j+b) := by
  unfold allowed debt at *
  cases e <;> simp only [Bool.false_eq_true, ite_false, ite_true] at *
  · rw [Nat.mul_add 2,Nat.add_mod]
    omega
  · rw [Nat.add_mod i a]
    split_ifs at * <;> omega

end
end Sections
