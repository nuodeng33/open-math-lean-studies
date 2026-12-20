module

public import GateBounds
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Tendsto

@[expose] public section

/-! Recruitment forces probe divergence for *all* initial states. -/
noncomputable section
open Filter
namespace MAIS.CoinLine
variable {L m : ℕ} {η : ℝ} {T : ℕ → Net m} {j : Fin m}

theorem Traj.live_persist (hT : Traj L η T) (hη : 0 ≤ η)
    (ha : 0 < (T 0 j).1) (i : Fin L) (n : ℕ) :
    z (T 0 j).2 i ≤ z (T n j).2 i := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [hT n]
    exact ih.trans (gate_le hη (ha.le.trans (hT.a_mono hη j (Nat.zero_le n)))
      (fun k => ip_train k i))

theorem Traj.unbounded (hT : Traj L η T) (hη : 0 < η)
    (hA : recruited L (T 0)) (M : ℝ) :
    ∃ n, M < f (T n) (probe L) := by
  by_contra! hf
  obtain ⟨j, i, ha, hi⟩ := hA
  obtain ⟨A, _, hb, _⟩ := hT.positive_bounds hη.le hf ha
  obtain ⟨B, hB⟩ := hT.all_train_bound hη.le hf i
  let b := 1 / ((L : ℝ) * (1 + Real.exp B))
  have hbpos : 0 < b := by have := Lpos i; unfold b; positivity
  have hb' (n : ℕ) : b ≤ beta (T n) i := by
    have := Lpos i
    exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (Real.exp_le_exp.mpr (hB n))) this.le)
  let δ := η * (b * z (T 0 j).2 i)
  have hδ : 0 < δ := mul_pos hη (mul_pos hbpos hi)
  have inc (n : ℕ) : (T n j).1 + δ ≤ (T (n+1) j).1 := by
    have hz := hT.live_persist hη.le ha i n
    rw [hT n]
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (mul_le_mul (hb' n) hz hi.le (beta_pos _ _).le) hη.le)).trans
      (readout_increment hη.le j i (hi.trans_le hz))
  have growth (n : ℕ) : (T 0 j).1 + (n : ℝ) * δ ≤ (T n j).1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      push_cast
      linarith only [ih, inc n]
  obtain ⟨n, hn⟩ := exists_nat_gt ((A - (T 0 j).1) / δ)
  linarith only [(div_lt_iff₀ hδ).mp hn, growth n, hb n]

/-- The recruitment implication in Theorem 1, with no exceptional initial states. -/
theorem Traj.recruitment_diverges (hT : Traj L η T) (hη : 0 < η) {k : ℕ}
    (hA : recruited L (T k)) :
    Tendsto (fun n => f (T n) (probe L)) atTop atTop := by
  refine tendsto_atTop.2 fun M => ?_
  obtain ⟨n, hn⟩ := (hT.tail k).unbounded hη hA M
  exact eventually_atTop.2 ⟨k+n, fun p hp => hn.le.trans (hT.probe_mono hη.le hp)⟩

def run (L : ℕ) (η : ℝ) (S : Net m) : ℕ → Net m :=
  Nat.rec S (fun _ X => step L η X)

theorem run_traj (L : ℕ) (η : ℝ) (S : Net m) : Traj L η (run L η S) :=
  fun _ => rfl

theorem Traj.dead_freezes (hT : Traj L η T) {k : ℕ} (hd : dead L (T k)) (n : ℕ) :
    T (k+n) = T k := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← Nat.add_assoc, hT (k+n), ih]
    exact frozen hd

def verdict (L : ℕ) (η : ℝ) (S : Net m) : Prop :=
  recruited L S ∨ recruited L (step L η S) ∨ 0 < f (step L η S) (probe L)

/-- Exact pathwise event behind Proposition 2, not a surrogate test on β. -/
theorem one_update_iff (hη : 0 < η) (hlarge : Large L η) (S : Net m) :
    (∃ n, 0 < f (run L η S n) (probe L)) ↔ verdict L η S := by
  have hT := run_traj L η S
  constructor
  · rintro ⟨n, hn⟩
    by_cases h₀ : recruited L S
    · exact Or.inl h₀
    by_cases h₁ : recruited L (step L η S)
    · exact Or.inr (Or.inl h₁)
    right; right
    have hd : dead L (run L η S 1) := no_recruitment_dead hη hlarge h₀ h₁
    have hpos : 0 < f (run L η S (1+n)) (probe L) :=
      hn.trans_le (hT.probe_mono hη.le (Nat.le_add_left n 1))
    rw [hT.dead_freezes hd n] at hpos
    exact hpos
  · rintro (h₀ | h₁ | hp)
    · exact hT.unbounded hη h₀ 0
    · obtain ⟨n, hn⟩ := (hT.tail 1).unbounded hη h₁ 0
      exact ⟨1+n, hn⟩
    · exact ⟨1, hp⟩

#print axioms Traj.recruitment_diverges
#print axioms one_update_iff
end MAIS.CoinLine
