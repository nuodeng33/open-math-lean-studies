module

public import LogRank.SieveFloor

/-! For rank n the full operator guarantee requires squared probe scale at least n divided by the squared threshold. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Sieve

open Finset Real
open scoped Classical
open Matrix Jet Moment Compression
variable {d t a e r : ℕ}
variable {H L I J Z Y : Type} [Fintype H] [Fintype L] [Fintype I] [Fintype J] [Fintype Z]
  {A : Y → Matrix H I ℝ} {F : Y → Matrix H J ℝ}
  {Q : Matrix Z (H × L) ℝ} {S : Matrix L I ℝ}
  {U V T : Finset Y}



variable {n : ℕ} {τ W : ℝ}

theorem level_exists (hn : 0 < n) (hn' : (n:ℝ) * τ^2 < 1)
    (hp : 0 < W) (hW : W * τ^2 < n) :
    ∃ s : ℝ, τ < s ∧ (n:ℝ) * s^2 ≤ 1 ∧ s^2 / n ≤ W⁻¹ := by
  have hnr : 0 < (n:ℝ) := by exact_mod_cast hn
  have h₁ : τ^2 < 1/(n:ℝ) := (lt_div_iff₀ hnr).mpr ((mul_comm _ _).trans_lt hn')
  have h₂ : τ^2 < (n:ℝ)/W := (lt_div_iff₀ hp).mpr ((mul_comm _ _).trans_lt hW)
  let x := min (1/(n:ℝ)) ((n:ℝ)/W)
  have hl : τ^2 < x := lt_min h₁ h₂
  have h := Real.sq_sqrt ((sq_nonneg _).trans hl.le)
  refine ⟨√x,?_,?_,?_⟩
  · exact Real.lt_sqrt_of_sq_lt hl
  · rw [h,mul_comm]
    exact (le_div_iff₀ hnr).mp (min_le_left _ _)
  · rw [h,div_le_iff₀ hnr,mul_comm,← div_eq_mul_inv]
    exact min_le_right _ _

theorem sharp_floor (hn : 0 < n) (ht : 0 < τ) (hn' : (n:ℝ) * τ^2 < 1)
    (hp : 0 < W) (hW : W * τ^2 < n) :
    ∃ A : Unit → Matrix (Fin n) (Fin n) ℝ,
      listRank (fun i => flat (A i)) ≤ 1 ∧
      (∀ i, LogRank.Angle.mass (A i) ≤ 1 ∧ (A i).rank = n) ∧
      ∀ (J : Type) [Fintype J] (R : Matrix (Fin n) J ℝ), LogRank.Angle.mass R ≤ 1 →
      ∃ (Q : Matrix Unit (Fin n × Unit) ℝ) (S : Matrix Unit (Fin n) ℝ),
      Contractive Q ∧ Contractive S ∧
      (∀ i, flat (A i * Sᵀ) = Qᵀ *ᵥ (fun _ => 1)) ∧
      (∀ w, w ⬝ᵥ w = 1 → probe Q R w ≤ W⁻¹) ∧
      ∀ U : Finset Unit, U.Nonempty → 2 * (small U A S τ).card < U.card := by
  obtain ⟨s,hs,h₁,h₂⟩ := level_exists hn hn' hp hW
  refine ⟨fun _ => diag n s,unit_list _,fun _ =>
    ⟨(diag_cost n s).trans_le h₁,diag_rank _ _ (ht.trans hs)⟩,?_⟩
  intro J _ R hR
  obtain ⟨Q,S,hQ,hS,he,hprobe,hfail⟩ := row_cost hn h₁ ht hs R hR
  refine ⟨Q,S,hQ,hS,fun _ => he,fun w hw => (hprobe w hw).trans h₂,?_⟩
  intro U hU
  simpa [small,hfail] using card_pos.mpr hU

end LogRank.Sieve
