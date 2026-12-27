module

public import RA18.SparseIndexRay
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A contraction on a codimension-one subspace. The first map need not be invertible. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Universal
open Matrix Finset
variable {ι : Type} [Fintype ι] {r m : ℕ}
    {A : Matrix ι (Fin r) ℝ} {w : ι → ℝ} {I : Finset ι}

variable {κ : Type} [Fintype κ] {F : Matrix ι (Fin r) ℝ} {G : Matrix κ (Fin r) ℝ}

private theorem orthogonal (hc : Fintype.card ι = r) (B : Matrix ι (Fin r) ℝ)
    {z : Fin r → ℝ} (hz : z ≠ 0) (hb : B *ᵥ z = 0) :
    ∃ u, sq u = 1 ∧ ∀ y, u ⬝ᵥ (B *ᵥ y) = 0 := by
  classical
  have hl : ¬ Function.Injective Bᵀ.mulVecLin := by
    intro hi
    have hr : B.rank = Fintype.card ι := by
      rw [← rank_transpose,← finrank_range_mulVecLin,LinearMap.finrank_range_of_inj hi,
        Module.finrank_pi]
    have hs : Function.Surjective B.mulVecLin := mulVec_surjective_iff_rank_eq_card.mpr hr
    exact hz ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      rw [Module.finrank_pi,Module.finrank_pi,Fintype.card_fin,hc])).mpr hs
        (hb.trans B.mulVec_zero.symm))
  unfold Function.Injective at hl
  push Not at hl
  obtain ⟨x,y,he,hn⟩ := hl
  let v := x-y
  have hv : Bᵀ *ᵥ v = 0 := by
    change Bᵀ *ᵥ x = Bᵀ *ᵥ y at he
    rw [show v = x-y from rfl,mulVec_sub,he,sub_self]
  have hp := (sq_nonnegative v).lt_of_ne (Ne.symm fun h =>
    (sub_ne_zero.mpr hn) ((sq_zero_iff v).mp h))
  refine ⟨(Real.sqrt (sq v))⁻¹ • v,?_,fun y => ?_⟩
  · rw [Index.euclid_smul,inv_pow,Real.sq_sqrt hp.le,inv_mul_cancel₀ hp.ne']
  rw [smul_dotProduct,dotProduct_mulVec,← mulVec_transpose,hv,zero_dotProduct,smul_zero]

private theorem extend (hc : Fintype.card ι = r) {f : Fin r → ℝ}
    {z : Fin r → ℝ} (hz : f ⬝ᵥ z = 1) (hf : ∀ x, f ⬝ᵥ x = 0 → F *ᵥ x = 0 → x = 0) :
    ∃ u : ι → ℝ, sq u = 1 ∧ ∀ b, u ⬝ᵥ b = 0 → ∃ x, f ⬝ᵥ x = 0 ∧ F *ᵥ x = b := by
  let B := F - vecMulVec (F *ᵥ z) f
  have hb (x) : B *ᵥ x = F *ᵥ x - (f ⬝ᵥ x) • (F *ᵥ z) := by
    rw [show B = F - _ from rfl,sub_mulVec,vecMulVec_mulVec]
    simp only [op_smul_eq_smul]
  have hn : z ≠ 0 := by
    intro h
    rw [h,dotProduct_zero] at hz
    exact zero_ne_one hz
  obtain ⟨u,hu,he⟩ := orthogonal hc B hn (by rw [hb,hz,one_smul,sub_self])
  let C := B + vecMulVec u f
  have hC (x) : C *ᵥ x = B *ᵥ x + (f ⬝ᵥ x) • u := by
    rw [show C = B + _ from rfl,add_mulVec,vecMulVec_mulVec]
    simp only [op_smul_eq_smul]
  have hd (x) : u ⬝ᵥ (C *ᵥ x) = f ⬝ᵥ x := by
    rw [hC,dotProduct_add,he,zero_add,dotProduct_smul,← sq_dot,hu,smul_eq_mul,mul_one]
  have hi : Function.Injective C.mulVecLin := by
    intro x y h
    have heq : C *ᵥ (x-y) = 0 := by
      change C *ᵥ x = C *ᵥ y at h
      rw [mulVec_sub,h,sub_self]
    have he₁ : f ⬝ᵥ (x-y) = 0 := by rw [← hd,heq,dotProduct_zero]
    apply sub_eq_zero.mp
    apply hf _ he₁
    simpa only [hC,hb,he₁,zero_smul,sub_zero,add_zero] using heq
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
    rw [Module.finrank_pi,Module.finrank_pi,Fintype.card_fin,hc])).mp hi
  refine ⟨u,hu,fun b h => ?_⟩
  obtain ⟨x,hx⟩ := hs b
  change C *ᵥ x = b at hx
  have hh : f ⬝ᵥ x = 0 := by rw [← hd,hx,h]
  exact ⟨x,hh,by simpa only [hC,hb,hh,zero_smul,sub_zero,add_zero] using hx⟩

theorem contract (hc : Fintype.card ι = r)
    (hf : ∀ x, F *ᵥ x = 0 → G *ᵥ x = 0 → x = 0)
    (hg : ∃ z, sq (F *ᵥ z) < sq (G *ᵥ z))
    (hn : ¬ Index.Two (fun x => sq (G *ᵥ x) - sq (F *ᵥ x))) :
    ∃ u : ι → ℝ, sq u = 1 ∧ ∀ b, u ⬝ᵥ b = 0 → ∃ x, F *ᵥ x = b ∧ sq (G *ᵥ x) ≤ sq b := by
  obtain ⟨z,hz⟩ := hg
  let f := (G *ᵥ z) ᵥ* G - (F *ᵥ z) ᵥ* F
  have he (x) : f ⬝ᵥ x = (G *ᵥ z) ⬝ᵥ (G *ᵥ x) - (F *ᵥ z) ⬝ᵥ (F *ᵥ x) := by
    rw [show f = _ - _ from rfl,sub_dotProduct,← dotProduct_mulVec,← dotProduct_mulVec]
  have hp : 0 < f ⬝ᵥ z := by rw [he,← sq_dot,← sq_dot];exact sub_pos.mpr hz
  have hb (x) (h : f ⬝ᵥ x = 0) : sq (G *ᵥ x) ≤ sq (F *ᵥ x) := by
    by_contra! ht
    apply hn
    refine ⟨z,x,fun a b hne => ?_⟩
    simp only [mulVec_add,mulVec_smul,Index.euclid_sum]
    have hh : (G *ᵥ z) ⬝ᵥ (G *ᵥ x) = (F *ᵥ z) ⬝ᵥ (F *ᵥ x) :=
      sub_eq_zero.mp ((he x).symm.trans h)
    rw [hh]
    rcases hne with ha | hb'
    · linarith only [mul_lt_mul_of_pos_left hz (sq_pos_of_ne_zero ha),
        mul_le_mul_of_nonneg_left ht.le (sq_nonneg b)]
    linarith only [mul_lt_mul_of_pos_left ht (sq_pos_of_ne_zero hb'),
      mul_le_mul_of_nonneg_left hz.le (sq_nonneg a)]
  obtain ⟨u,hu,hs⟩ := extend (F := F) (f := f) (z := (f ⬝ᵥ z)⁻¹ • z) hc
    (by rw [dotProduct_smul,smul_eq_mul,inv_mul_cancel₀ hp.ne']) (fun x h hx =>
      hf x hx ((sq_zero_iff _).mp (le_antisymm ((hb x h).trans_eq ((sq_zero_iff _).mpr hx))
        (sq_nonnegative _))))
  refine ⟨u,hu,fun b h => ?_⟩
  obtain ⟨x,hf,hx⟩ := hs b h
  exact ⟨x,hx,(hb x hf).trans_eq (congrArg sq hx)⟩

end RA18.Weight.Universal
