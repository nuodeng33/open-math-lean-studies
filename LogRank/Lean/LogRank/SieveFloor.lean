module

public import LogRank.SieveAxis

/-! Even on one label, every probe leaves some row of a scaled identity cheap. -/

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



variable {n : ℕ} {s τ : ℝ}

theorem cheap_row (hn : 0 < n) {R : Matrix (Fin n) J ℝ}
    (hr : LogRank.Angle.mass R ≤ 1) :
    ∃ j : Fin n, ∑ k, (R j k)^2 ≤ 1/(n:ℝ) := by
  by_contra! h
  have he : (univ : Finset (Fin n)).Nonempty := ⟨⟨0,hn⟩,mem_univ _⟩
  have hlt := sum_lt_sum_of_nonempty he (fun j _ => h j)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one_div,
    div_self (by positivity),← LogRank.Angle.mass_sum] at hlt
  exact hlt.not_ge hr

theorem row_cost (hn : 0 < n) (hs : (n:ℝ)*s^2 ≤ 1) (ht : 0 < τ) (hx : τ < s)
    (R : Matrix (Fin n) J ℝ) (hr : LogRank.Angle.mass R ≤ 1) :
    ∃ (Q : Matrix Unit (Fin n × Unit) ℝ) (S : Matrix Unit (Fin n) ℝ),
      Contractive Q ∧ Contractive S ∧
      flat (diag n s * Sᵀ) = Qᵀ *ᵥ (fun _ => 1) ∧
      (∀ w, w ⬝ᵥ w = 1 → probe Q R w ≤ s^2 / n) ∧ ¬ opLE (diag n s * Sᵀ) τ := by
  obtain ⟨j,hj⟩ := cheap_row hn hr
  have ha : s^2 ≤ 1 :=
    (le_mul_of_one_le_left (sq_nonneg s) (by exact_mod_cast hn : 1 ≤ (n:ℝ))).trans hs
  refine ⟨pick j s,axis j,pick_short j ha,axis_short _,diag_image _ _,?_,diag_reject j ht hx⟩
  intro w hw
  rw [pick_price _ _ _ hw,div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left hj (sq_nonneg _)

theorem diag_cost (n : ℕ) (s : ℝ) :
    LogRank.Angle.mass (diag n s) = (n:ℝ)*s^2 := by
  rw [diag,adv_mass_smul,LogRank.Angle.mass,transpose_one,one_mul]
  simp [mul_comm]

theorem diag_rank (n : ℕ) (s : ℝ) (hs : 0 < s) :
    (diag n s).rank = n := by
  rw [← Matrix.finrank_range_mulVecLin]
  have hx : (diag n s).mulVecLin.range = ⊤ := by
    apply top_unique
    intro v _
    exact ⟨s⁻¹ • v, by rw [mulVecLin_apply,diag,smul_mulVec,one_mulVec,
      smul_inv_smul₀ hs.ne']⟩
  rw [hx]
  simp

omit [Fintype H] [Fintype I] in
theorem unit_list (M : Matrix H I ℝ) : listRank (fun _ : Unit => flat M) ≤ 1 := by
  let D : Matrix (H × I) Unit ℝ := Matrix.of fun i _ => flat M i
  have h := listRank_generated D (fun _ : Unit => fun _ => (1:ℝ))
  have he : (D *ᵥ fun _ => (1:ℝ)) = flat M := by
    ext i
    simp [D,mulVec,dotProduct]
  simpa only [he,Fintype.card_unit] using h

end LogRank.Sieve
