module

public import LogRank.Graft
public import LogRank.PaneFlowBase

/-! A finite list of unit representatives for a coordinate mesh. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Graft

open Finset Matrix Moment Real PaneFlow
open scoped Classical

variable {X H Y : Type} [Fintype H] [Fintype Y]
  {K m n : ℕ} {x : X → H → ℝ} {U W : Finset X} {S : Y → Matrix H (Fin m) ℝ}

abbrev Grid (n m : ℕ) := Fin m → Fin (2*n+1)

private theorem coord_bound {c : Fin m → ℝ} (hc : c ⬝ᵥ c = 1) (i : Fin m) :
    -1 ≤ c i ∧ c i ≤ 1 := by
  have hh : c i * c i ≤ 1 := (single_le_sum (s := univ) (f := fun j => c j * c j)
    (fun j _ => mul_self_nonneg _) (mem_univ i)).trans_eq hc
  constructor <;> nlinarith

private def bin (n : ℕ) (c : Fin m → ℝ) (hc : c ⬝ᵥ c = 1) : Grid n m := fun i =>
  ⟨⌊(c i + 1) * n⌋₊, Nat.lt_succ_of_le (by
    have hb := coord_bound hc i
    have h₀ : 0 ≤ (c i + 1) * (n : ℝ) :=
      mul_nonneg (by linarith) (Nat.cast_nonneg _)
    have h₁ : (c i + 1) * (n : ℝ) ≤ 2 * n :=
      mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    exact_mod_cast (Nat.floor_le h₀).trans h₁)⟩

private theorem bin_close (hn : 0 < n) {c d : Fin m → ℝ} (hc : c ⬝ᵥ c = 1)
    (hd : d ⬝ᵥ d = 1) (h : bin n c hc = bin n d hd) (i : Fin m) :
    |c i - d i| ≤ 1 / (n : ℝ) := by
  have hh := congrArg Fin.val (congrFun h i)
  change ⌊(c i + 1) * n⌋₊ = ⌊(d i + 1) * n⌋₊ at hh
  have hlo (u : Fin m → ℝ) (hu : u ⬝ᵥ u = 1) :
      (⌊(u i + 1) * n⌋₊ : ℝ) ≤ (u i + 1) * n :=
    Nat.floor_le (mul_nonneg (by linarith [(coord_bound hu i).1]) (Nat.cast_nonneg _))
  have hl := hlo c hc
  have hh' := Nat.lt_floor_add_one ((c i + 1) * n)
  rw [hh] at hl hh'
  rw [le_div_iff₀ (by positivity),← abs_of_pos (show 0 < (n:ℝ) by positivity),← abs_mul,
    abs_le]
  constructor <;> linarith [hlo d hd,Nat.lt_floor_add_one ((d i + 1) * n)]

theorem grid_exists (hm : 0 < m) (hn : 0 < n) :
    ∃ f : Grid n m → Fin m → ℝ, (∀ g, f g ⬝ᵥ f g = 1) ∧
      ∀ c : Fin m → ℝ, c ⬝ᵥ c = 1 → ∃ g, (c - f g) ⬝ᵥ (c - f g) ≤ (m:ℝ) / (n:ℝ)^2 := by
  have hc₀ : ∃ c : Fin m → ℝ, c ⬝ᵥ c = 1 :=
    ⟨Pi.single ⟨0,hm⟩ 1, by simp⟩
  have h (g : Grid n m) :
      ∃ d : Fin m → ℝ, d ⬝ᵥ d = 1 ∧
        ∀ c (hc : c ⬝ᵥ c = (1:ℝ)), bin n c hc = g → ∀ i, |c i - d i| ≤ 1 / (n:ℝ) := by
    by_cases h' : ∃ d : Fin m → ℝ, ∃ hd : d ⬝ᵥ d = 1, bin n d hd = g
    · obtain ⟨d,hd,hg⟩ := h'
      exact ⟨d,hd,fun _ hc he => bin_close hn hc hd (he.trans hg.symm)⟩
    obtain ⟨d,hd⟩ := hc₀
    exact ⟨d,hd,fun c hc hg => (h' ⟨c,hc,hg⟩).elim⟩
  choose f hu hv using h
  refine ⟨f,hu,fun c hc => ⟨bin n c hc,?_⟩⟩
  have hh := hv (bin n c hc) c hc rfl
  rw [dotProduct]
  apply le_trans (b := ∑ _ : Fin m, (1 / (n : ℝ))^2)
  · apply sum_le_sum
    intro i _
    rw [Pi.sub_apply,← sq,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hh i) _
  simp [div_eq_mul_inv]

end LogRank.Graft
