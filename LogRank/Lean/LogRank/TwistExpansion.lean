module

public import LogRank.TwistCharge

/-! Diffuse diagonal mass must expand under sign conjugation.
The sparse exceptional cells can also be estimated by second moments. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Angle

open Finset Matrix
variable {I J X Y Z : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y] [Fintype Z]
  {A B C D H G P Q R S T U V : Matrix I I ℝ} {M : Matrix I J ℝ}

open Real
variable {a b t : ℝ} {z : X → Z → ℝ} {p : X → ℝ}


open Module
variable {U₀ V₀ : Functions X} {f : X → Y → Bool} {u m k r : ℕ}


variable {q : Y → ℝ} {A : Matrix X X ℝ}

theorem nuclear_progress (hu : 0 < u) (hf : ¬Rich u f) (hq : ∑ y, q y ^ 2 = 1)
    (hr : ((bitMatrix f).rank + 1)*A.rank ≤ 2^u) (hd : Diffuse u q A) :
    u * diagSum A ≤ 2 * nuclear (twist f q A) := by
  obtain ⟨E,he,h⟩ := twist_obstruction hu hf hq hr
  linarith only [h,mul_le_mul_of_nonneg_left (hd.lost he) (Nat.cast_nonneg (α := ℝ) u)]

theorem mass_le_nuclear (M : Matrix I J ℝ) : mass M ≤ (nuclear M)^2 := by
  obtain ⟨n,_,B,C,h,hb,hc⟩ := nuclear_factors M
  calc
    _ ≤ (∑ i, B i ⬝ᵥ B i) * ∑ j, C.col j ⬝ᵥ C.col j := by
      rw [h,mass_sum,Finset.sum_mul_sum]
      exact sum_le_sum fun i _ => sum_le_sum fun j _ => cs (B i) (C.col j)
    _ = mass B * mass C := by
      rw [← mass_trans C,mass_sum,mass_sum]
      simp only [Matrix.col,dotProduct,transpose_apply,sq]
    _ ≤ _ := by rw [hb,sq]; exact mul_le_mul_of_nonneg_left hc (nuclear_nn _)

theorem Frame.thin_right {V : Functions X} (F : Frame V) (hr : ∀ x, A x ∈ V)
    (ha : ∀ x, F.lev x ≤ a) :
    (∑ x, (A x x)^2) ≤ a * mass A := by
  rw [mass_sum,Finset.mul_sum]
  apply sum_le_sum
  intro x _
  apply (F.eval_sq (hr x) x).trans
  simp only [sq,dotProduct]
  exact mul_le_mul_of_nonneg_right (ha x) (sum_nonneg fun _ _ => mul_self_nonneg _)

theorem narrow_progress (hu : 0 < u) (hf : ¬Rich u f)
    (hq : ∑ y, q y ^ 2 = 1)
    (hr : ((bitMatrix f).rank + 1)*A.rank ≤ 2^u)
    (he : (u:ℝ)^2 * (Fintype.card X * (Fintype.card Y:ℝ)) *
      ((∑ x, (A x x)^2) * ∑ y, (q y)^4) ≤ 2^u * (nuclear A)^2) :
    u * diagSum A ≤ 2 * nuclear (twist f q A) := by
  obtain ⟨E,hE,h⟩ := twist_obstruction hu hf hq hr
  have hg : u * discarded E q A ≤ nuclear A := by
    apply le_of_sq_le_sq _ (nuclear_nn _)
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^u)
    rw [mul_pow]
    apply le_trans _ he
    have hi := mul_le_mul_of_nonneg_left (discarded_sq E A q)
      (by positivity : 0 ≤ (2:ℝ)^u * (u:ℝ)^2)
    rw [← mul_assoc]
    apply hi.trans
    rw [← mul_assoc,mul_comm ((2:ℝ)^u),mul_assoc ((u:ℝ)^2)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hE.real.le (sq_nonneg _)) (by positivity)
  linarith only [h,hg,nuclear_twist A f hq]

theorem subspace_progress {V : Functions X} (F : Frame V)
    (hu : 0 < u) (hf : ¬Rich u f) (hq : ∑ y, q y ^ 2 = 1)
    (hr : ((bitMatrix f).rank + 1)*finrank ℝ V ≤ 2^u)
    (hA : ∀ x, A x ∈ V) (ha : 0 ≤ a) (hl : ∀ x, F.lev x ≤ a)
    (hc : (u:ℝ)^2 * (Fintype.card X * (Fintype.card Y:ℝ)) *
      (a * ∑ y, (q y)^4) ≤ 2^u) :
    u * diagSum A ≤ 2 * nuclear (twist f q A) := by
  have hr' : A.rank ≤ finrank ℝ V := by
    rw [← rank_transpose A,← Matrix.finrank_span_range_col]
    apply Submodule.finrank_mono
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    exact hA x
  apply narrow_progress hu hf hq ((Nat.mul_le_mul_left _ hr').trans hr)
  have hx := (F.thin_right hA hl).trans
    (mul_le_mul_of_nonneg_left (mass_le_nuclear _) ha)
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx
    (show 0 ≤ ∑ y, (q y)^4 by positivity)) (by positivity))
  calc
    _ = (u:ℝ)^2 * (Fintype.card X * (Fintype.card Y:ℝ)) *
      (a * ∑ y, (q y)^4) * (nuclear A)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (sq_nonneg _)

theorem nuclear_psd (hA : A.PosSemidef) :
    nuclear A = A.trace := by
  classical
  obtain ⟨B,hb,he⟩ := root_exists hA
  have hm : mass B = A.trace := by rw [mass,sym hb,he]
  have h := nuclear_charge B B
  rw [he,hm,← sq] at h
  exact le_antisymm (le_of_sq_le_sq h hA.trace_nonneg) (nuclear_trace A)

theorem diagSum_psd (hA : A.PosSemidef) :
    diagSum A = A.trace := by
  exact sum_congr rfl fun _ _ => abs_of_nonneg hA.diag_nonneg

end LogRank.Angle
