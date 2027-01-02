module

public import LogRank.LumenOrdinary

/-! Extracting a fast witness when fewer than half the labels are small. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Lumen

open Finset Real
open scoped Classical
open Matrix Jet Moment Compression
variable {d t q : ℕ}

variable {H L I Z Y : Type} [Fintype H] [Fintype L] [Fintype I] [Fintype Z]
    {Q : Matrix Z (H × L) ℝ} {S : Matrix L I ℝ} {A : Y → Matrix H I ℝ}
    {U V : Finset Y}

theorem choose (hR : MatchScale.Room d 0 t) (hq : 1 ≤ q)
    (h : Regular ((t:ℝ)^(4*d+8*q+4)) (fun i => flat (A i)) U)
    (_hQ : Contractive Q) (hS : Contractive S)
    {b : Y → Z → ℝ} (hb : ∀ i ∈ U, b i ⬝ᵥ b i ≤ 1)
    (hv : ∀ i ∈ U, flat (A i * Sᵀ) = Qᵀ *ᵥ b i)
    (hp : ∀ w : L → ℝ, w ⬝ᵥ w = 1 → avg U (fun i => probe Q (A i) w) ≤ ((t:ℝ)^(4*d+30))⁻¹) :
    U.card ≤ 2*(small U A S ((t^d:ℕ):ℝ)⁻¹).card ∨
      ∃ V : Finset Y, V.Nonempty ∧ ∃ C : Frost.Witness Q d t V, Fast C q := by
  classical
  by_cases hs : U.card ≤ 2*(small U A S ((t^d:ℕ):ℝ)⁻¹).card
  · exact Or.inl hs
  have ht₀ := hR.pos
  have hn : 0 < ((t^d:ℕ):ℝ) := by positivity
  have hn' : 0 < ((t^d:ℕ):ℝ)⁻¹ := by positivity
  let V := U.filter fun i => ¬opLE (A i * Sᵀ) ((t^d:ℕ):ℝ)⁻¹
  have hV : V ⊆ U := filter_subset _ _
  have hm : (small U A S ((t^d:ℕ):ℝ)⁻¹).card + V.card = U.card :=
    card_filter_add_card_filter_not _
  have hl : U.card ≤ 2 * V.card := by omega
  let P (i : V) := principalOf (t := ((t^d:ℕ):ℝ)⁻¹) (M := A i * Sᵀ) (mem_filter.mp i.property).2
  have hf : (∑ i : V, ∑ j : V,
      if ¬ Split Q d t q (P i).v (P j).w then (1:ℝ) else 0) ≤
      2 * exp (-(t:ℝ)^(2*d+2*q+3)) * (V.card:ℝ)^2 := by
    rw [sum_comm]
    apply le_trans (sum_le_sum (s := (univ : Finset V)) fun j _ =>
      section_tail hR h hS.trans hV P (hp _ (P j).unit))
    rw [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]
    calc
      _ ≤ (V.card:ℝ) * (2 * V.card * exp (-(t:ℝ)^(2*d+2*q+3))) := by
        have h₀ : (U.card : ℝ) ≤ 2 * V.card := by exact_mod_cast hl
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₀ (exp_pos _).le)
          (Nat.cast_nonneg _)
      _ = _ := by ring
  refine Or.inr ⟨V,card_pos.mp (by omega),{
    v := fun i => (P i).v
    w := fun i => (P i).w
    B := fun i => (P i).B
    c := fun i => (P i).level⁻¹ • b i
    left := fun i => (P i).unit_v hn'
    right := fun i => (P i).unit
    apply_left := fun i => (P i).action
    apply_right := fun i => (P i).adjoint hn'
    short_trans := fun i => ((P i).short hn').trans
    budget := fun i => by simpa using (P i).price hn' (hb i (hV i.property))
    lift := fun i => (P i).lift (hv i (hV i.property))
    tail := ordinary_tail hR hq hf
  }, hf⟩

end LogRank.Lumen
