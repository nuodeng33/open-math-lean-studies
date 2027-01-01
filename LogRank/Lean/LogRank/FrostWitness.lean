module

public import LogRank.FrostWitnessSection

/-! A low retained-energy tail gives decompositions for independent sample pairs. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Frost

open Finset Real
open scoped Classical
open Matrix Jet Moment Compression
variable {d t e : ℕ}

variable {H L I Z Y : Type} [Fintype H] [Fintype L] [Fintype I] [Fintype Z]
    {Q : Matrix Z (H × L) ℝ} {S : Matrix L I ℝ} {A : Y → Matrix H I ℝ}
    {U V : Finset Y}

private theorem section_tail (hR : MatchScale.Room d e t)
    (h : Regular ((t:ℝ)^(4*d+8)) (fun i => flat (A i)) U)
    (hS : Contractive Sᵀ) (hV : V ⊆ U)
    (P : ∀ i : V, Principal (A i * Sᵀ) ((t^d:ℕ):ℝ)⁻¹)
    {w : L → ℝ}
    (hp : avg U (fun i => probe Q (A i) w) ≤ ((t:ℝ)^(4*d+30))⁻¹) :
    (∑ i : V, if ¬ Split Q d t (P i).v w then (1:ℝ) else 0) ≤
      U.card * exp (-(t:ℝ)^(2*d+3)) := by
  have ht : 0 < (t:ℝ) := by exact_mod_cast hR.pos
  obtain ⟨G,hG⟩ := shrink_exists (sectionAt Q w)ᵀ (by positivity : 0 < 1/(t:ℝ)^(2*d+12))
  have hg : Contractive G := hG.short
  let f (i : Y) := test (stack G I) (flat (A i))
  have hm : (t:ℝ)^(4*d+8) * avg U f ≤
      (t:ℝ)^(6*d+32) * avg U (fun i => probe Q (A i) w) := by
    rw [← avg_mul, ← avg_mul]
    exact avg_mono fun i _ => section_scale hR hG (A i)
  have hb : 2*((t:ℝ)^(4*d+8)*avg U f)+2*(1+(t:ℝ)^(2*d+3)) ≤ (t:ℝ)^(2*d+4) := by
    exact (add_le_add_left (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 2))
      _).trans (MatchScale.level hR hp)
  have hc : Controlled ((t:ℝ)^(4*d+8)) U f :=
    h.controlled (by positivity) (hg.stack I)
  have hd := hc.tail h.1 _ hb
  let g (i : Y) := if (t:ℝ)^(2*d+4) < (t:ℝ)^(4*d+8) * f i then (1:ℝ) else 0
  change avg U g ≤ exp (-(t:ℝ)^(2*d+3)) at hd
  have hu := mul_le_mul_of_nonneg_left hd (card_real h.1).le
  rw [avg_times h.1] at hu
  apply le_trans _ hu
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hV (fun i _ _ => by
    change 0 ≤ g i
    unfold g
    split <;> norm_num))
  rw [← sum_coe_sort V g]
  apply sum_le_sum
  intro i _
  unfold g
  split
  · rename_i hbad
    have hx : (t:ℝ)^(2*d+4) < (t:ℝ)^(4*d+8) * f i :=
      lt_of_not_ge fun hle => hbad (section_split hR hG (P i) hS hle)
    rw [ite_eq_left hx]
  split <;> norm_num

theorem choose (hR : MatchScale.Room d e t)
    (h : Regular ((t:ℝ)^(4*d+8)) (fun i => flat (A i)) U)
    (_hQ : Contractive Q) (hS : Contractive S)
    {b : Y → Z → ℝ} (hb : ∀ i ∈ U, b i ⬝ᵥ b i ≤ 1)
    (hv : ∀ i ∈ U, flat (A i * Sᵀ) = Qᵀ *ᵥ b i)
    (hp : ∀ w : L → ℝ, w ⬝ᵥ w = 1 → avg U (fun i => probe Q (A i) w) ≤ ((t:ℝ)^(4*d+30))⁻¹) :
    U.card ≤ 2*(small U A S ((t^d:ℕ):ℝ)⁻¹).card ∨
      ∃ V : Finset Y, V.Nonempty ∧ Nonempty (Witness Q d t V) := by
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
    section_tail hR h hS.trans hV P (hp _ (P j).unit))
  rw [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]
  calc
    _ ≤ (V.card:ℝ) * (2 * V.card * exp (-(t:ℝ)^(2*d+3))) := by
      have h₀ : (U.card : ℝ) ≤ 2 * V.card := by exact_mod_cast hl
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₀ (exp_pos _).le)
        (Nat.cast_nonneg _)
    _ = _ := by ring

end LogRank.Frost
