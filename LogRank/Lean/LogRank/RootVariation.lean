module

public import LogRank.TransportAxes

/-! Directional control from two quadratic forms, stated on a
single real vector. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Angle

open Finset Matrix
variable {I J X Y Z : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y] [Fintype Z]
  {A B C D H G P Q R S T U V : Matrix I I ℝ} {M : Matrix I J ℝ}

open Real
variable {s t : ℝ} {u v w : I → ℝ}

def short (A : Matrix I I ℝ) :=
  ∀ u, (A *ᵥ u) ⬝ᵥ (A *ᵥ u) ≤ u ⬝ᵥ u

theorem nn (u : I → ℝ) : 0 ≤ u ⬝ᵥ u := sum_nonneg fun _ _ => mul_self_nonneg _

theorem adj (hc : C.PosSemidef) (u v : I → ℝ) :
    u ⬝ᵥ C *ᵥ v = C *ᵥ u ⬝ᵥ v := by
  rw [dotProduct_mulVec,← mulVec_transpose,sym hc]

theorem cs (u v : I → ℝ) : (u ⬝ᵥ v)^2 ≤ (u ⬝ᵥ u)*(v ⬝ᵥ v) := by
  simpa only [dotProduct,sq] using sum_mul_sq_le_sq_mul_sq univ u v

theorem test_cs (hd : short D) (u v : I → ℝ) :
    |u ⬝ᵥ D *ᵥ v| ≤ √(u ⬝ᵥ u) * √(v ⬝ᵥ v) := by
  rw [← sqrt_mul (nn u)]
  apply le_sqrt_of_sq_le
  rw [sq_abs]
  exact (cs _ _).trans (mul_le_mul_of_nonneg_left (hd v) (nn u))

theorem variance (u v : I → ℝ) (s : ℝ) :
    (v - s • u) ⬝ᵥ (v - s • u) = v ⬝ᵥ v - 2*s*(u ⬝ᵥ v)+s^2*(u ⬝ᵥ u) := by
  simp only [sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,dotProduct_comm v u]
  ring

theorem monotone_root (hc : C.PosSemidef) (ht : 0 ≤ t) (v : I → ℝ) :
    t^2 * (v ⬝ᵥ v) ≤ (C *ᵥ v + t • v) ⬝ᵥ (C *ᵥ v + t • v) := by
  have hv : 0 ≤ v ⬝ᵥ C *ᵥ v := by simpa using hc.dotProduct_mulVec_nonneg v
  simp only [add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul,
    dotProduct_comm (C *ᵥ v) v]
  linarith only [nn (C *ᵥ v),mul_nonneg ht hv]

theorem dir_variance (hs : 0 < s) (he : (H *ᵥ u) ⬝ᵥ (H *ᵥ u) = s^2 * (u ⬝ᵥ u)) :
    (H *ᵥ u - s • u) ⬝ᵥ (H *ᵥ u - s • u) = 2*s*(s*(u ⬝ᵥ u) - u ⬝ᵥ H *ᵥ u) ∧
      0 ≤ s*(u ⬝ᵥ u) - u ⬝ᵥ H *ᵥ u := by
  have h : (H *ᵥ u - s • u) ⬝ᵥ (H *ᵥ u - s • u) = 2*s*(s*(u ⬝ᵥ u) - u ⬝ᵥ H *ᵥ u) := by
    rw [variance,he]
    ring
  exact ⟨h,nonneg_of_mul_nonneg_right (h ▸ nn (H *ᵥ u - s • u)) (by positivity)⟩

theorem root_variance (hc : C.PosSemidef) (hh : C*C=H) (ht : 0 ≤ t) (u : I → ℝ) :
    t^2*((C *ᵥ u - t • u) ⬝ᵥ (C *ᵥ u - t • u)) ≤
      (H *ᵥ u - t^2 • u) ⬝ᵥ (H *ᵥ u - t^2 • u) := by
  have he := monotone_root hc ht (C *ᵥ u - t • u)
  rw [mulVec_sub,mulVec_smul,mulVec_mulVec,hh,smul_sub,smul_smul,← sq,
    sub_add_sub_cancel] at he
  exact he

theorem mismatch (hc : C.PosSemidef) (hh : C*C=H) (hd : short D)
    (he : (H *ᵥ u) ⬝ᵥ (H *ᵥ u) = s^2 * (u ⬝ᵥ u)) (hs : 0 ≤ s) :
    |H *ᵥ u ⬝ᵥ D *ᵥ u - C *ᵥ u ⬝ᵥ D *ᵥ (C *ᵥ u)| ≤
      3 * (√(s*(u ⬝ᵥ u) + u ⬝ᵥ H *ᵥ u) * √(s*(u ⬝ᵥ u) - u ⬝ᵥ H *ᵥ u)) := by
  let a := s * (u ⬝ᵥ u)
  let b := u ⬝ᵥ H *ᵥ u
  let w := C *ᵥ u
  have hw : b = w ⬝ᵥ w := by
    change u ⬝ᵥ H *ᵥ u = _
    rw [← hh,← mulVec_mulVec,adj hc]
  have ha : 0 ≤ a := mul_nonneg hs (nn _)
  have hb : 0 ≤ b := hw.symm ▸ nn w
  rcases hb.eq_or_lt with hz|hp
  · have hdw : w = 0 := dotProduct_self_eq_zero.mp (hw.symm.trans hz.symm)
    have hdu : H *ᵥ u = 0 := by rw [← hh,← mulVec_mulVec,show C *ᵥ u = 0 from hdw,mulVec_zero]
    simp only [hdu,zero_dotProduct,show C *ᵥ u = 0 from hdw,sub_zero,abs_zero]
    positivity
  have hu : 0 < u ⬝ᵥ u := (nn u).lt_of_ne fun hz => by
    have hu := dotProduct_self_eq_zero.mp hz.symm
    apply hp.ne'
    rw [hw,show w = 0 by unfold w; rw [hu,mulVec_zero],zero_dotProduct]
  let t := √(b/(u ⬝ᵥ u))
  have ht : 0 ≤ t := sqrt_nonneg _
  have ht' : t^2 * (u ⬝ᵥ u) = b := by
    rw [show t^2 = _ from sq_sqrt (div_nonneg hb hu.le),div_mul_cancel₀ b hu.ne']
  let e := H *ᵥ u - t^2 • u
  let z := t • u
  have hd₁ : (u ⬝ᵥ u)*(e ⬝ᵥ e) = (a+b)*(a-b) := by
    unfold e
    rw [variance,he]
    unfold a
    change _ * (_ - _ * b + _) = _
    rw [← ht']
    ring
  have hd₂ : z ⬝ᵥ z = b := by
    unfold z
    rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,← sq,ht']
  have hd₃ : b*((w-z) ⬝ᵥ (w-z)) ≤ (a+b)*(a-b) := by
    rw [← hd₁,← ht',mul_comm (t^2),mul_assoc]
    exact mul_le_mul_of_nonneg_left (root_variance hc hh ht u) hu.le
  have hd₄ : |e ⬝ᵥ D *ᵥ u| ≤ √((a+b)*(a-b)) := by
    rw [← hd₁,sqrt_mul hu.le,mul_comm]
    exact test_cs hd e u
  have hd₅ : |(w-z) ⬝ᵥ D *ᵥ z| ≤ √((a+b)*(a-b)) := by
    apply le_trans (test_cs hd _ _)
    rw [hd₂,mul_comm,← sqrt_mul hb]
    exact sqrt_le_sqrt hd₃
  have hd₆ : |w ⬝ᵥ D *ᵥ (w-z)| ≤ √((a+b)*(a-b)) := by
    apply le_trans (test_cs hd _ _)
    rw [← hw,← sqrt_mul hb]
    exact sqrt_le_sqrt hd₃
  have hi : H *ᵥ u ⬝ᵥ D *ᵥ u - w ⬝ᵥ D *ᵥ w =
      (e ⬝ᵥ D *ᵥ u - (w-z) ⬝ᵥ D *ᵥ z) - w ⬝ᵥ D *ᵥ (w-z) := by
    unfold e z
    simp only [sub_dotProduct,mulVec_sub,dotProduct_sub,smul_dotProduct,dotProduct_smul,
      mulVec_smul,smul_eq_mul]
    ring
  change |H *ᵥ u ⬝ᵥ D *ᵥ u - w ⬝ᵥ D *ᵥ w| ≤ 3 * (√(a+b) * √(a-b))
  rw [hi,← sqrt_mul (add_nonneg ha hb)]
  apply (abs_sub _ _).trans
  apply (add_le_add (abs_sub _ _) le_rfl).trans
  linarith only [hd₄,hd₅,hd₆]

end LogRank.Angle
