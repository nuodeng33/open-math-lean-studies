module

public import LogRank.ForkFourier

/-! Apply the matched test after the Fourier transform. A zero Fourier
mass needs no auxiliary probability law. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Fork

open Finset Matrix Real
open scoped Classical
open LogRank.Spread

variable {G L D : Type} [Fintype G] [Fintype L] [Fintype D] [AddCommGroup G]

private theorem scale_dot (r : ℝ) (v : L → ℝ) :
    (r • v) ⬝ᵥ (r • v) = r^2 * (v ⬝ᵥ v) := by
  rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,sq,mul_assoc]

theorem uniform_test (ht : Binary G) (W : Frame G) (p : Law G) (Q : Matrix D (G × L) ℝ)
    (c : G → D → ℝ) (f : G → L → ℝ) (a : ℝ) (q : Law G) (B : ℝ)
    (he : ∀ g x l, (Qᵀ *ᵥ c g) (x,l) = (Real.sqrt (p.val x) * W.char x g) * f g l)
    (hu : ∀ y, fourier W f y ⬝ᵥ fourier W f y = B*q.val y)
    (hp : ∀ v : L → ℝ, (∑ x, p.val x *
      ((Q.submatrix id (fun l => (x,l)) *ᵥ v) ⬝ᵥ
       (Q.submatrix id (fun l => (x,l)) *ᵥ v))) ≤ a*(v ⬝ᵥ v))
    (ha : 0 ≤ a) :
    B * Real.exp (-(Fork.loss p q)) ≤
      ((Fintype.card G:ℝ)⁻¹ * ∑ g, c g ⬝ᵥ c g)*a := by
  rcases le_or_gt B 0 with hb|hb
  · exact (mul_nonpos_of_nonpos_of_nonneg hb (exp_pos _).le).trans
      (mul_nonneg (mul_nonneg (by positivity) (sum_nonneg fun _ _ => Angle.nn _)) ha)
  let r := (Real.sqrt B)⁻¹
  have hr : r^2 = B⁻¹ := by unfold r; rw [inv_pow,Real.sq_sqrt hb.le]
  have hcol (z x : G) (l : L) :
      (Qᵀ *ᵥ (r • fourier W c z)) (x,l) =
      Real.sqrt (p.val x) * (r • fourier W f (z+x)) l := by
    rw [mulVec_smul,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
      pull W p Q c f he,mul_left_comm]
  have hnorm y : (r • fourier W f y) ⬝ᵥ (r • fourier W f y) = q.val y := by
    rw [scale_dot,hu,hr,inv_mul_cancel_left₀ hb.ne']
  have h := matched ht p q Q (fun z => r • fourier W c z)
    (fun y => r • fourier W f y) a hcol hnorm hp
  simp only [scale_dot,hr,← Finset.mul_sum,parseval] at h
  rwa [mul_assoc,le_inv_mul_iff₀ hb] at h

theorem restricted_test (ht : Binary G) (W : Frame G) (p : Law G)
    (Q : Matrix D (G × L) ℝ) (c : G → D → ℝ) (f : G → L → ℝ)
    (a : ℝ) (S : Finset G) (t : ℝ)
    (he : ∀ g x l, (Qᵀ *ᵥ c g) (x,l) = (Real.sqrt (p.val x) * W.char x g) * f g l)
    (hp : ∀ v : L → ℝ, (∑ x, p.val x *
      ((Q.submatrix id (fun l => (x,l)) *ᵥ v) ⬝ᵥ
       (Q.submatrix id (fun l => (x,l)) *ᵥ v))) ≤ a*(v ⬝ᵥ v))
    (hr : ∀ q : Law G, supp q ⊆ S → Fork.loss p q ≤ t)
    (hs : ∀ y ∉ S, fourier W f y = 0)
    (ha : 0 ≤ a) :
    ((Fintype.card G:ℝ)⁻¹ * ∑ g, f g ⬝ᵥ f g) * Real.exp (-t) ≤
      ((Fintype.card G:ℝ)⁻¹ * ∑ g, c g ⬝ᵥ c g)*a := by
  rw [← parseval W f]
  let B := ∑ y, fourier W f y ⬝ᵥ fourier W f y
  rcases le_or_gt B 0 with hb|hb
  · exact (mul_nonpos_of_nonpos_of_nonneg hb (exp_pos _).le).trans
      (mul_nonneg (mul_nonneg (by positivity) (sum_nonneg fun _ _ => Angle.nn _)) ha)
  let q : Law G := ⟨fun y => (fourier W f y ⬝ᵥ fourier W f y) / B,by
    refine ⟨fun y => div_nonneg (Angle.nn _) hb.le,?_⟩
    rw [← Finset.sum_div]
    exact div_self hb.ne'⟩
  have hu (y) : fourier W f y ⬝ᵥ fourier W f y = B*q.val y :=
    (mul_div_cancel₀ _ hb.ne').symm
  have hsub : supp q ⊆ S := by
    intro y hy
    by_contra h
    have hv := (mem_supp.mp hy).ne'
    apply hv
    change (fourier W f y ⬝ᵥ fourier W f y) / B = 0
    rw [hs y h,zero_dotProduct,zero_div]
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg (hr q hsub))) hb.le).trans
    (uniform_test ht W p Q c f a q B he hu hp ha)

end LogRank.Fork
