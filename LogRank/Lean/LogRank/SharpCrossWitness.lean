module

public import LogRank.SharpCrossTail

/-! The two principal directions and their coefficients are selected
before testing independent labels at the common cutoff. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Jet.SharpCross

open Finset Matrix Moment Compression Real

variable {H L I Z Y : Type} [Fintype H] [Fintype L] [Fintype I] [Fintype Z]
    {Q : Matrix Z (H × L) ℝ} {S : Matrix L I ℝ} {A : Y → Matrix H I ℝ}
    {U V : Finset Y} {n a r e : ℕ} {t : ℝ}

structure Witness (Q : Matrix Z (H × L) ℝ) (n : ℕ) (t : ℝ) (V : Finset Y) where
  v : V → H → ℝ
  w : V → L → ℝ
  B : V → Matrix H L ℝ
  c : V → Z → ℝ
  left : ∀ i, v i ⬝ᵥ v i = 1
  right : ∀ i, w i ⬝ᵥ w i = 1
  apply_left : ∀ i, B i *ᵥ w i = v i
  apply_right : ∀ i, (B i)ᵀ *ᵥ v i = w i
  short_trans : ∀ i, Contractive (B i)ᵀ
  budget : ∀ i, c i ⬝ᵥ c i ≤ (n:ℝ)^2
  lift : ∀ i, flat (B i) = Qᵀ *ᵥ c i
  tail : (∑ i, ∑ j, if 1/t^218 < test Q (tens (v i) (w j)) then (1:ℝ) else 0)
      ≤ 2 * exp (-t^164) * (V.card:ℝ)^2

private theorem section_tail (ht : 16 ≤ t) (he : (n:ℝ) = t^64)
    (h : Regular ((n:ℝ)^8) (fun i => flat (A i)) U)
    (hQ : Contractive Q) (hS : Contractive Sᵀ) (hV : V ⊆ U)
    (P : ∀ i : V, Principal (A i * Sᵀ) (n:ℝ)⁻¹)
    {w : L → ℝ} (hw : w ⬝ᵥ w = 1)
    (hp : avg U (fun i => probe Q (A i) w) ≤ ((n:ℝ)^6)⁻¹) :
    (∑ i : V, if 1/t^218 < test Q (tens (P i).v w) then (1:ℝ) else 0) ≤
      U.card * exp (-t^164) := by
  have ht₀ : 0 < t := by linarith only [ht]
  have hn : 0 < (n:ℝ) := he.symm ▸ (by positivity : 0 < t^64)
  have hk : 0 < (n:ℝ)^8 := by positivity
  have hb := (h.probe_controlled hk hQ hw).tail h.1 (t^164) (level ht he hp)
  let f (i : Y) := if t^166 < (n:ℝ)^8 * probe Q (A i) w then (1:ℝ) else 0
  change avg U f ≤ exp (-t^164) at hb
  have hu := mul_le_mul_of_nonneg_left hb (card_real h.1).le
  rw [avg_times h.1] at hu
  apply le_trans _ hu
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hV (fun i _ _ => by
    change 0 ≤ f i
    unfold f
    split <;> norm_num))
  rw [← sum_coe_sort V f]
  apply sum_le_sum
  intro i _
  unfold f
  split
  · rename_i hlarge
    have hg := (P i).gain (by positivity) hS Q w
    have hh : t^166 < (n:ℝ)^8 * probe Q (A i) w := by
      rw [← threshold ht he]
      exact mul_lt_mul_of_pos_left
        ((mul_lt_mul_of_pos_left hlarge (by positivity)).trans_le hg) hk
    rw [ite_eq_left hh]
  split <;> norm_num

theorem choose (ht : 16 ≤ t) (he : (n:ℝ) = t^64)
    (h : Regular ((n:ℝ)^8) (fun i => flat (A i)) U)
    (hQ : Contractive Q) (hS : Contractive S)
    {b : Y → Z → ℝ} (hb : ∀ i ∈ U, b i ⬝ᵥ b i ≤ 1)
    (hv : ∀ i ∈ U, flat (A i * Sᵀ) = Qᵀ *ᵥ b i)
    (hp : ∀ w : L → ℝ, w ⬝ᵥ w = 1 → avg U (fun i => probe Q (A i) w) ≤ ((n:ℝ)^6)⁻¹) :
    U.card ≤ 2*(small U A S (n:ℝ)⁻¹).card ∨
      ∃ V : Finset Y, V.Nonempty ∧ Nonempty (Witness Q n t V) := by
  classical
  by_cases hs : U.card ≤ 2*(small U A S (n:ℝ)⁻¹).card
  · exact Or.inl hs
  have ht₀ : 0 < t := by linarith only [ht]
  have hn : 0 < (n:ℝ) := he.symm ▸ (by positivity : 0 < t^64)
  have hn' : 0 < (n:ℝ)⁻¹ := by positivity
  let V := U.filter fun i => ¬opLE (A i * Sᵀ) (n:ℝ)⁻¹
  have hV : V ⊆ U := filter_subset _ _
  have hm : (small U A S (n:ℝ)⁻¹).card + V.card = U.card :=
    card_filter_add_card_filter_not _
  have hl : U.card ≤ 2 * V.card := by omega
  let P (i : V) := principalOf (t := (n:ℝ)⁻¹) (M := A i * Sᵀ) (mem_filter.mp i.property).2
  refine Or.inr ⟨V,card_pos.mp (by omega),⟨{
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
    tail := ?_
  }⟩⟩
  rw [sum_comm]
  apply le_trans (sum_le_sum (s := (univ : Finset V)) fun j _ =>
    section_tail ht he h hQ hS.trans hV P (P j).unit (hp _ (P j).unit))
  rw [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]
  calc
    _ ≤ (V.card:ℝ) * (2 * V.card * exp (-t^164)) := by
      have h₀ : (U.card : ℝ) ≤ 2 * V.card := by exact_mod_cast hl
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₀ (exp_pos _).le)
        (Nat.cast_nonneg _)
    _ = _ := by ring

end LogRank.Jet.SharpCross
