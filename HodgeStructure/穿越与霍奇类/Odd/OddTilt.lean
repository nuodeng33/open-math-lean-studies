import Mathlib.Algebra.Order.Archimedean.Real.Basic
import OddShell

noncomputable section
namespace OddCube
variable {V W : Type}

variable {d i : ℕ} {j : Fin d} {ε a b c u : ℝ}

def corner (a b : ℝ) :=
  0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ b ∧ b ≤ 1 ∧ (a = 1 ∨ b = 1)

theorem tiltNear (hj : j.val = i+1) (he : 0 ≤ ε)
    (h : corner a b) (g : corner c u) (ha : |a-c| ≤ ε) (hb : |b-u| ≤ ε) :
    Near (Tiny ε i) (Tiny ε (i+1)) (tilt j a b) (tilt j c u) := by
  intro l hl r hr
  have hm (v w : ℝ) (p : |v-w| ≤ ε) (x y : ℝ) (ex : x=v ∨ x=w)
      (ey : y=v ∨ y=w) : x ≤ y + ε := by
    have ht := abs_le.mp p
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> linarith
  have hloc (y : Cube d) (hy : y ∈ r) :
      ∃ x ∈ l, ∃ e f, (e = a ∨ e = c) ∧ (f = b ∨ f = u) ∧ y = tilt j e f x := by
    obtain ⟨x,hx,hy'⟩ := hr y hy
    rcases hy' with rfl|rfl
    · exact ⟨x,hx,a,b,.inl rfl,.inl rfl,rfl⟩
    · exact ⟨x,hx,c,u,.inr rfl,.inr rfl,rfl⟩
  constructor
  · intro x hx
    obtain ⟨z,hz,heq⟩ := hr _ hx
    rcases heq with rfl|rfl
    · exact tiltBound (hl.1 _ hz) hj h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
    · exact tiltBound (hl.1 _ hz) hj g.1 g.2.1 g.2.2.1 g.2.2.2.1 g.2.2.2.2
  · intro x hx y hy k
    obtain ⟨z,hz,e,f,ef,fg,rfl⟩ := hloc _ hx
    obtain ⟨z',hz',e',f',ef',fg',rfl⟩ := hloc _ hy
    by_cases t : k = j
    · simpa only [tilt,ite_eq_left t] using hm _ _ ha e e' ef ef'
    · simp only [tilt,ite_eq_right t]
      exact clipped (hl.2 z hz z' hz' k) (hm _ _ hb f f' fg fg') (hm _ _ hb f' f fg' fg)

theorem sample (he : 0 < ε) :
    ∃ (n : ℕ) (t : ℕ → ℝ), t 0 = 0 ∧ t n = 1 ∧
      (∀ m, m ≤ n → 0 ≤ t m ∧ t m ≤ 1) ∧
      (∀ m, |t m - t (m+1)| ≤ ε) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (1 / ε)
  have hp := lt_trans (div_pos zero_lt_one he) hn
  refine ⟨n, fun m => (m:ℝ)/n, by simp, div_self hp.ne', ?_,?_⟩
  · intro m hm
    exact ⟨div_nonneg (Nat.cast_nonneg _) hp.le,
      (div_le_one hp).mpr (Nat.cast_le.mpr hm)⟩
  · intro m
    rw [← sub_div,Nat.cast_add,Nat.cast_one,sub_add_cancel_left,abs_div,
      abs_of_pos hp,abs_neg,abs_one]
    apply (div_le_iff₀ hp).mpr
    rw [mul_comm]
    exact ((div_lt_iff₀ he).mp hn).le

end OddCube
