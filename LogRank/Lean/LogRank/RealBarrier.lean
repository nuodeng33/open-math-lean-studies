module

public import LogRank.RelativeScale

/-! Bounded entries and ordinary real rank do imply an
absolute bound, but they do not give the corresponding
relative bound even when every entry is positive. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Saddle

open Finset Real
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    {a b u v : ℝ} {w s t : I → ℝ} {F : Matrix X Y ℝ} {r n k h : ℕ}

open Paths
variable {d m : ℕ} {T : Potential X Y}

open LogRank.Positive PolygonXC

variable {P : Bits d → X → ℝ} {Q : Bits d → Y → ℝ}

theorem no_relative (hm : 1 ≤ m) (hn : (6:ℝ)*(log n-log (baseMass m)) < m) :
    ¬ ∃ T, Relative (exampleTable m) n T := by
  rintro ⟨T,ht⟩
  exact hn.not_ge (example_constraint hm ht)

theorem real_barrier (A p : ℕ) :
    ∃ k₀, 0 < k₀ ∧ ∀ k : ℕ, k₀ ≤ k →
      let F := exampleTable (2^k)
      let n := 2^(A*height F.rank^p)
      (∀ x y, 0 < F x y ∧ F x y ≤ 1/2) ∧ height F.rank ≤ 8*k ∧
      (∃ U, Controls F (16*scale F.rank) U ∧ Invariant F U) ∧
      (¬ ∃ T, Relative F n T) ∧ ¬ Width F n := by
  obtain ⟨k₀,hk,he⟩ := fee_small A p 6
  refine ⟨k₀,hk,fun k hv => ?_⟩
  let F := exampleTable (2^k)
  let h := A*height F.rank^p
  have hm : 1 ≤ 2^k := Nat.two_pow_pos k
  have h₁ : ∀ x y, F x y ≤ 1 := fun x y => (example_range hm x y).2.trans (by norm_num)
  have h₂ : (6:ℝ)*(h+2*(k:ℝ)+4) < (↑(2^k:ℕ):ℝ) := by exact_mod_cast he k hv
  have hb := no_relative (n := 2^h) hm
    ((mul_le_mul_of_nonneg_left (log_mass k h) (by norm_num : (0:ℝ) ≤ 6)).trans_lt h₂)
  exact ⟨example_range hm,rank_scale (hk.trans_le hv),
    controls (fun x y => by rw [abs_of_pos (example_range hm x y).1]; exact h₁ x y),
    hb,fun hw => hb (relative h₁ hw)⟩

end LogRank.Saddle
