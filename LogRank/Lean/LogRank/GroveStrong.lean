module

public import LogRank.GroveLength

/-! Every later real matrix is tested on its full auxiliary space, at a freely specified inverse rank power. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Grove

open Finset Real
open scoped Classical
open Matrix Moment Compression Canopy
variable {H J X Y Z I : Type} [Fintype H] [Fintype J] [Fintype Z]
  {U V : Finset X} {T : Finset Y} {x : X → H → ℝ} {η ε L c : ℝ}
  {s : Finset I} {v : I → H → ℝ} {m n k b r : ℕ}


open LogRankConjecture
variable {f : X → Y → Bool} {y : Y → H → ℝ} {a d t u : ℕ}

def reserve (a r : ℕ) := (a+3)*height r

theorem positive (a r : ℕ) : 0 < reserve a r := by
  unfold reserve
  have := height_pos r
  positivity

theorem rate_compare (a r : ℕ) :
    1/(2:ℝ)^(reserve a r) + 1/(2:ℝ)^(reserve a r) ≤ 1/((r:ℝ)+1)^(a+2) := by
  have h₀ : (r:ℝ)+1 ≤ (2:ℝ)^(height r) := by
    exact_mod_cast (show r+1 ≤ 2^height r from lt_two_height r)
  have h₁ : 2 ≤ (2:ℝ)^height r :=
    le_self_pow₀ (by norm_num) (height_pos r).ne'
  have h₂ := mul_le_mul (pow_le_pow_left₀ (by positivity) h₀ (a+2)) h₁
    (by norm_num) (by positivity)
  rw [reserve, Nat.mul_comm, pow_mul, show a+3=a+2+1 by omega, pow_succ]
  field_simp
  linarith only [h₂]

def Strong (m a r : ℕ) (U : Finset X) (x : X → H → ℝ) : Prop :=
  ∀ {J Z : Type} [Fintype J] [Fintype Z] (Q : Matrix Z (Deck H J m) ℝ),
    ∃ V ⊆ U, (U.card:ℝ) - V.card ≤ U.card * (1 / ((r:ℝ)+1)^(a+2)) ∧
      ∀ i : ℕ → X, Uses V m i →
        Angle.mass (action Q x i) ≤ (1/((r:ℝ)+1)^(a+2)) * Angle.mass Q

theorem strengthen (hd : 2 ≤ d)
    (h : SeparatedTail U x (1/(d:ℝ)) (U.card * exp (-5*reserve a r))) :
    Strong (steps d (reserve a r)) a r U x := by
  intro J Z _ _ Q
  have hp := positive a r
  obtain ⟨_,hm,_,hpow⟩ := steps_bounds hd hp
  obtain ⟨V,hV,hc,hv⟩ := all_actions h (by positivity) (by positivity)
    (by positivity : 0 < 2^(reserve a r)) Q
  have hr := rate_compare a r
  refine ⟨V,hV,hc.trans ((raw_loss hm).trans (mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_right (by positivity)).trans hr) (Nat.cast_nonneg _))),
    fun i hi => (hv i hi).trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ (Angle.mass_nn _)
  rw [Nat.cast_pow, Nat.cast_ofNat,div_pow,one_pow]
  exact (add_le_add le_rfl (one_div_le_one_div_of_le (by positivity) hpow)).trans hr

end LogRank.Grove
