module

public import LogRank.SampleAverage

/-! Finite descent with a cost for restricting the population and one potential per surviving label. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.FacetFlow

open Finset Real
open scoped Classical
open Moment
variable {I J H L Z Y : Type} [Fintype I] [Fintype J] [Fintype H] [Fintype L] [Fintype Z]
    {U V T : Finset Y} {k s a m : ℝ}


theorem log_cost {c C : ℝ} (hu : U.Nonempty) (hv : V.Nonempty) (ht : T.Nonempty)
    (h : log ((U.card:ℝ) / V.card) ≤ c)
    (h' : log ((V.card:ℝ) / T.card) ≤ C) :
    log ((U.card:ℝ) / T.card) ≤ c + C := by
  have hd := add_le_add h h'
  rw [← Real.log_mul (div_pos (card_real hu) (card_real hv)).ne'
    (div_pos (card_real hv) (card_real ht)).ne',div_mul_div_cancel₀ (card_real hv).ne'] at hd
  exact hd

theorem fall {A : Type} {R D : ℝ} {n : ℕ}
    (live : Finset Y → A → Prop) (weight : A → Y → ℝ)
    (hu : U.Nonempty) (hd : 0 ≤ D) {init : A} (beginning : live U init)
    (cap : ∀ i ∈ U, weight init i < (n:ℝ) * R)
    (floor : ∀ V b, live V b → ∀ i ∈ V, 0 ≤ weight b i)
    (step : ∀ V ⊆ U, V.Nonempty → log ((U.card:ℝ) / V.card) ≤ (n:ℝ) * D →
      ∀ b, live V b →
      ∃ W ⊆ V, W.Nonempty ∧ log ((V.card:ℝ) / W.card) ≤ D ∧
      ∃ c, live W c ∧ ∀ i ∈ W, weight c i + R ≤ weight b i) : False := by
  have go (j : ℕ) (hj : j ≤ n) :
      ∃ V ⊆ U, V.Nonempty ∧ log ((U.card:ℝ) / V.card) ≤ (j:ℝ) * D ∧
      ∃ b, live V b ∧ ∀ i ∈ V, weight b i + (j:ℝ) * R ≤ weight init i := by
    induction j with
    | zero =>
      exact ⟨U,Subset.rfl,hu,by simp [(card_real hu).ne'],init,beginning,fun _ _ => by simp⟩
    | succ j ih =>
      obtain ⟨V,hv,hne,hcost,b,hb,hw⟩ := ih (by omega)
      have hlim := hcost.trans (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (show j ≤ n by omega)) hd)
      obtain ⟨W,hsub,hne',hp,c,hc,hfall⟩ := step V hv hne hlim b hb
      refine ⟨W,hsub.trans hv,hne',?_,c,hc,?_⟩
      · rw [Nat.cast_succ,add_mul,one_mul]
        exact log_cost hu hne hne' hcost hp
      intro i hi
      rw [Nat.cast_succ,add_mul,one_mul]
      linarith only [hw i (hsub hi),hfall i hi]
  obtain ⟨V,hv,⟨i,hi⟩,_,b,hb,hw⟩ := go n le_rfl
  exact (cap i (hv hi)).not_ge ((le_add_of_nonneg_left (floor V b hb i hi)).trans (hw i hi))

end LogRank.FacetFlow
