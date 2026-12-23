module

public import DiffuseObstruction.Distribution

@[expose] public section
namespace MultiplicationBudget.DiffuseObstruction
open Packing Packing.Scale Pools CutRanks Variations AlgebraicBoundary Finset SharpLimits Specialization
noncomputable section

open Filter Topology

variable {A : Type} [Fintype A] {μ : A → ℝ}

def copies (μ : A → ℝ) (N : ℕ) (a : A) :=
  ⌊((N:ℝ)+Fintype.card A)*μ a⌋₊

abbrev Points (μ : A → ℝ) (N : ℕ) := Σ a : A, Fin (copies μ N a)

def label (μ : A → ℝ) (N : ℕ) (x : Points μ N) := x.1

def inflation (n N : ℕ) := 1+(n:ℝ)/N

lemma scale_ratio (n L : ℕ) :
    ∃ N : ℕ, 0 < N ∧ inflation n N ≤ 2 ∧ inflation n N^L ≤ 2 := by
  have lim : Tendsto (fun N : ℕ => (n:ℝ)/N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have one := lim.const_add 1
  rw [add_zero] at one
  have many := one.pow L
  rw [one_pow] at many
  obtain ⟨N,pos,h₁,h₂⟩ := ((eventually_gt_atTop 0).and
    ((one.eventually (gt_mem_nhds (by norm_num : (1:ℝ)<2))).and
    (many.eventually (gt_mem_nhds (by norm_num : (1:ℝ)<2))))).exists
  exact ⟨N,pos,h₁.le,h₂.le⟩

lemma point_count (p : Probability μ) (N : ℕ) : N ≤ Fintype.card (Points μ N) := by
  have le : ∑ a, (((N:ℝ)+Fintype.card A)*μ a) ≤ ∑ a, ((copies μ N a:ℝ)+1) :=
    sum_le_sum fun _ _ => (Nat.lt_floor_add_one _).le
  rw [←mul_sum,p.mass,mul_one,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one] at le
  simp only [Points,Fintype.card_sigma,Fintype.card_fin]
  exact_mod_cast (le_of_add_le_add_right le)

lemma inflation_pos (n N : ℕ) : 0 ≤ inflation n N := by unfold inflation; positivity

variable [DecidableEq A]

lemma label_mass (μ : A → ℝ) (N : ℕ) (a : A) :
    freq (label μ N) a = (copies μ N a:ℝ)/Fintype.card (Points μ N) := by
  rw [freq,Fintype.expect_eq_sum_div_card,Fintype.sum_sigma]
  congr 1
  rw [Finset.sum_eq_single a]
  · simp [label]
  · intro b _ ne
    simp [label,ne]
  simp

theorem label_bound (p : Probability μ) {N : ℕ} (h : 0 < N) (a : A) :
    freq (label μ N) a ≤ inflation (Fintype.card A) N * μ a := by
  have m := point_count p N
  have pos := h.trans_le m
  have pa := p.nonneg a
  rw [label_mass]
  apply (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (by exact_mod_cast m : (N:ℝ) ≤ Fintype.card (Points μ N))).trans
  rw [div_le_iff₀ (by positivity)]
  apply (Nat.floor_le (by positivity : 0 ≤ ((N:ℝ)+Fintype.card A)*μ a)).trans_eq
  unfold inflation
  field_simp

end
end MultiplicationBudget.DiffuseObstruction
