module

public import LogRank.CrossSection

/-! Dichotomy for the sampled list, through the crossed tail for two independent top directions. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Moment

open Finset Matrix Real
variable {I J Y : Type} [Fintype I] [Fintype J]
  {U V T : Finset Y} {K : ℝ} {w : Y → I → ℝ}

variable {H L Z : Type} [Fintype H] [Fintype L] [Fintype Z]
  {A : Y → Matrix H I ℝ} {Q : Matrix Z (H × L) ℝ} {S : Matrix L I ℝ} {t : ℝ}


theorem Regular.cross (h : Regular K (fun i => flat (A i)) U)
    (hK : 1 < K) (ht : 0 < t) (hQ : Contractive Q) (hS : Contractive S)
    {b : Y → Z → ℝ} (hb : ∀ i ∈ U, b i ⬝ᵥ b i ≤ 1)
    (he : ∀ i ∈ U, flat (A i * Sᵀ) = Qᵀ *ᵥ b i)
    (hp : ∀ w : L → ℝ, w ⬝ᵥ w = 1 → avg U (fun i => probe Q (A i) w) ≤ K⁻¹) :
    U.card ≤ 2 * (small U A S t).card ∨
      ∃ V ⊆ U, U.card ≤ 2 * V.card ∧ Nonempty (CrossWitness Q K t V) := by
  classical
  by_cases hs : U.card ≤ 2 * (small U A S t).card
  · exact Or.inl hs
  let V := U.filter fun i => ¬ opLE (A i * Sᵀ) t
  have hv : V ⊆ U := filter_subset _ _
  have hmm : (small U A S t).card + V.card = U.card :=
    card_filter_add_card_filter_not _
  have hm : U.card ≤ 2 * V.card := by omega
  let P (i : V) := principalOf (t := t) (M := A i * Sᵀ) (mem_filter.mp i.property).2
  refine Or.inr ⟨V,hv,hm,⟨{
    v := fun i => (P i).v
    w := fun i => (P i).w
    B := fun i => (P i).B
    c := fun i => (P i).level⁻¹ • b i
    left := fun i => (P i).unit_v ht
    right := fun i => (P i).unit
    apply_left := fun i => (P i).action
    apply_right := fun i => (P i).adjoint ht
    short := fun i => (P i).short ht
    short_trans := fun i => ((P i).short ht).trans
    budget := fun i => (P i).price ht (hb i (hv i.property))
    lift := fun i => (P i).lift (he i (hv i.property))
    tail := h.cross_tail hK ht hQ hS.trans hv hm P hp
  }⟩⟩

theorem CrossWitness.mass_bound (e : CrossWitness Q K t V) (hQ : Contractive Q)
    (i : V) : Angle.mass (e.B i) ≤ (t⁻¹)^2 := by
  have hh := (hQ.trans (e.c i)).trans (e.budget i)
  rw [test,← e.lift,dotProduct,Fintype.sum_prod_type] at hh
  simpa only [Angle.mass_sum,flat,sq] using hh

end LogRank.Moment
