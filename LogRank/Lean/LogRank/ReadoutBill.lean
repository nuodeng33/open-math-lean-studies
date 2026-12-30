module

public import LogRank.ReadoutLift
public import LogRank.PhotonRobust

/-! Every device fitting a row subset pays for separating that subset, even for bounded real outputs. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Readout

open Finset Real
open scoped Classical
open Matrix LogRankConjecture StructureCompetition
variable {X Y I J K : Type} {r k d n m j : ℕ} {f : X → Y → Bool}
variable {a b p q t : ℝ}

open Photon
variable [Fintype X] [Nonempty X] [Fintype Y]

omit [Fintype X] [Nonempty X] in
theorem charge (f : X → Y → Bool) (D : Device Y a b)
    (ha : 16 ≤ a) (ht : 0 ≤ t) (hu : t < 1/2)
    (h : ∀ i, strategyErr profiles D ((bitMatrix f).row i) < t) :
    ∃ (I : Type) (_ : Fintype I) (z : Matrix X I ℝ),
      (Fintype.card I : ℝ) ≤ b+1 ∧ (∀ i, z i ⬝ᵥ z i = 1) ∧ all_splits f z (factor a t) := by
  obtain ⟨v,u,L,hv,ho,hc,hr,he⟩ := realizations D f (by linarith) h
  refine ⟨_,_,signal v u,?_,signal_unit _ _ hv ho,?_⟩
  · have hw := D.width
    rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_unit,Fintype.card_fin,Fintype.card_fin]
    push_cast
    linarith
  intro S T hsub hs hd y c hlow hhigh
  have hh := robust_charge v u L ha (by linarith : 0 < 1-2*t) (by linarith)
    hv ho hc hr he hsub hs hd y c hlow hhigh
  unfold SplitFee factor Share
  dsimp only
  exact le_trans (le_of_eq (by ring)) hh

theorem factor_pos (ha : 16 ≤ a) (ht : t < 1/2) : 0 < factor a t := by
  have h₁ : 0 < 1-2*t := by linarith
  have h₂ := Real.log_pos (by linarith : 1 < a)
  have h₃ : 0 < a := by linarith
  unfold factor
  positivity

theorem bill (f : X → Y → Bool) (D : Device Y a b)
    (hi : Function.Injective f) (ha : 16 ≤ a) (ht : 0 ≤ t) (hu : t < 1/2)
    (h : ∀ i, strategyErr profiles D ((bitMatrix f).row i) < t) :
    factor a t * (log (Fintype.card X))^2 ≤ 4*((commMatrix f).rank:ℝ)*log (b+1) ∧
    ∀ θ : ℝ, 0 < θ → θ ≤ 1 →
      factor a t * log (Fintype.card X) ≤
        (commMatrix f).rank * (factor a t*θ) + 2*log (1/θ)*log (b+1) := by
  obtain ⟨I,_,z,hI,hz,hs⟩ := charge f D ha ht hu h
  have hf := (factor_pos ha hu).le
  have h₀ : 0 < (Fintype.card I:ℝ) := by
    cases isEmpty_or_nonempty I with
    | inl h₀ =>
      obtain ⟨x⟩ := ‹Nonempty X›
      have he := hz x
      simp [dotProduct] at he
    | inr h₀ => positivity
  have hl := log_le_log h₀ hI
  constructor
  · have hb := row_budget hz hf hs univ_nonempty hi.injOn
    rw [card_univ] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left hl (by positivity))
  intro θ hθ hθ'
  have hb := linear_cost hz hf hs hθ hθ' univ_nonempty hi.injOn
  rw [card_univ] at hb
  have hn := log_nonneg ((one_le_div hθ).mpr hθ')
  exact hb.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hl (by positivity)))

end LogRank.Readout
