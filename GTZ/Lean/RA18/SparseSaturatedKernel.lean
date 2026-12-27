module

public import RA18.SparseSaturated
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An explicit kernel basis for a nonnegative contact, and strict rank bounds at both ends. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Saturated
open Matrix Finset
variable {ι : Type} [Fintype ι] {r m : ℕ}
    {A : Matrix ι (Fin r) ℝ} {U : Frame r m} {w : ι → ℝ} {I : Finset ι}

theorem not_flat (hm : Minimum A w) (hr : 2 ≤ r) (hc : I.card = r)
    (hi : Wins A w I) : ¬ ∀ x, gap A w I x = 0 := by
  classical
  intro hn
  obtain ⟨i,hi',j,hj,hij⟩ := one_lt_card.mp (show 1 < I.card by omega)
  obtain ⟨z,hz⟩ := hi.interpolate hm.full hm.pos hc (fun _ => 1)
  have hj' : A j ≠ 0 := by
    intro he
    have hy : A j ⬝ᵥ z = 1 := congrFun hz ⟨j,hj⟩
    rw [he,zero_dotProduct] at hy
    exact zero_ne_one hy
  obtain ⟨T,hT,h⟩ := contact_spans hm i hj'
  have ht : (T.erase i).card < r := by
    rw [card_erase_of_mem hT.mem,hT.card]
    omega
  obtain ⟨x,hx,hq⟩ := small_cut A ht
  have he : ∑ k ∈ T, ((A *ᵥ x) k)^2 = ((A *ᵥ x) i)^2 :=
    sum_eq_single_of_mem i hT.mem (fun k hk hk' =>
      sq_eq_zero_iff.mpr (hq k (mem_erase.mpr ⟨hk',hk⟩)))
  have hh := sub_eq_zero.mp (hn x)
  have hu : ((A *ᵥ x) i)^2 ≤ cost A w x :=
    (single_le_sum (f := fun k => ((A *ᵥ x) k)^2) (fun _ _ => sq_nonneg _) hi').trans_eq hh
  have hz' : gap A w T x = 0 :=
    le_antisymm (sub_nonpos.mpr (he.trans_le hu)) (hT.psd x)
  have hjx : (A *ᵥ x) j ≠ 0 := h x hx hz'
  have hl : ((A *ᵥ x) j)^2 ≤ ∑ k ∈ I.erase i, ((A *ᵥ x) k)^2 :=
    single_le_sum (f := fun k => ((A *ᵥ x) k)^2) (fun _ _ => sq_nonneg _)
      (mem_erase.mpr ⟨hij.symm,hj⟩)
  rw [← add_sum_erase I _ hi'] at hh
  rw [gap,he] at hz'
  linarith only [sq_pos_of_ne_zero hjx,hz',hl,hh]

variable [DecidableEq ι]
def slack (A : Matrix ι (Fin r) ℝ) (w : ι → ℝ) (I : Finset ι) : Frame r r :=
  Aᵀ * diagonal (fun i => (if i ∈ I then 1 else 0)-w i) * A

theorem slack_eval (A : Matrix ι (Fin r) ℝ) (w : ι → ℝ) (I : Finset ι)
    (x : Fin r → ℝ) : x ⬝ᵥ (slack A w I *ᵥ x) = gap A w I x := by
  rw [slack,← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,vecMul_transpose]
  unfold gap cost dotProduct
  simp_rw [mulVec_diagonal]
  have he (i) : (A *ᵥ x) i * (((if i ∈ I then (1:ℝ) else 0)-w i) * (A *ᵥ x) i) =
      (if i ∈ I then ((A *ᵥ x) i)^2 else 0) - w i*((A *ᵥ x) i)^2 := by
    split <;> ring
  simp_rw [he]
  rw [sum_sub_distrib,← sum_filter,filter_mem_eq_inter,univ_inter]

theorem kernel_iff (hi : Wins A w I) (x : Fin r → ℝ) :
    gap A w I x = 0 ↔ slack A w I *ᵥ x = 0 := by
  have hs : (slack A w I).PosSemidef := by
    refine posSemidef_iff_dotProduct_mulVec.mpr ⟨?_,?_⟩
    · simp [slack,Matrix.IsHermitian,conjTranspose_eq_transpose_of_trivial,Matrix.mul_assoc]
    intro y
    rw [star_trivial,slack_eval]
    exact sub_nonneg.mpr (hi y)
  rw [← hs.dotProduct_mulVec_zero_iff,star_trivial,slack_eval]

theorem coordinates (hi : Wins A w I) :
    ∃ (m : ℕ) (U : Frame r m), (slack A w I).rank + m = r ∧
      Function.Injective U.mulVec ∧
      ∀ x, gap A w I x = 0 ↔ ∃ z, U *ᵥ z = x := by
  let L := (slack A w I).mulVecLin
  let m := Module.finrank ℝ (LinearMap.ker L)
  have he : Module.finrank ℝ (Fin m → ℝ) = Module.finrank ℝ (LinearMap.ker L) := by
    rw [Module.finrank_pi,Fintype.card_fin]
  let e := LinearEquiv.ofFinrankEq (Fin m → ℝ) (LinearMap.ker L) he
  let f := (LinearMap.ker L).subtype.comp e.toLinearMap
  refine ⟨m,LinearMap.toMatrix' f,?_,?_,fun x => ?_⟩
  · have hp := L.finrank_range_add_finrank_ker
    rw [Module.finrank_pi,Fintype.card_fin] at hp
    rw [← finrank_range_mulVecLin]
    exact hp
  · intro x y h
    rw [LinearMap.toMatrix'_mulVec,LinearMap.toMatrix'_mulVec] at h
    exact e.injective (Subtype.ext h)
  rw [kernel_iff hi]
  constructor
  · intro h
    obtain ⟨z,hz⟩ := e.surjective ⟨x,h⟩
    exact ⟨z,by rw [LinearMap.toMatrix'_mulVec]; exact congrArg Subtype.val hz⟩
  rintro ⟨z,rfl⟩
  rw [LinearMap.toMatrix'_mulVec]
  exact (e z).property

end RA18.Weight.Saturated
