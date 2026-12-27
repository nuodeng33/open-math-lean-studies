module

public import RA18.SparseSaturatedEnergy
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Any nonzero contact kernel dimension with weighted GTZ in that dimension is strictly smaller than the rank of the exterior. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Saturated
open Matrix Finset
variable {ι : Type} [Fintype ι] {r m : ℕ}
    {A : Matrix ι (Fin r) ℝ} {U : Frame r m} {w : ι → ℝ} {I : Finset ι}

omit [Fintype ι] in
theorem full_of_sum {f : ι → ℝ} (h : ∀ z, z ≠ 0 →
    0 < ∑ i ∈ I, f i * ((A *ᵥ (U *ᵥ z)) i)^2) :
    Function.Injective (cut A I * U).mulVec := by
  intro x y he
  by_contra hn
  have hz : cut A I *ᵥ (U *ᵥ (x-y)) = 0 := by rw [mulVec_mulVec,mulVec_sub,he,sub_self]
  apply (h (x-y) (sub_ne_zero.mpr hn)).ne'
  refine sum_eq_zero fun i hi => ?_
  have hv : (A *ᵥ (U *ᵥ (x-y))) i = 0 := congrFun hz ⟨i,hi⟩
  rw [hv]
  norm_num

omit [Fintype ι] in
theorem mass_pos (hm : 1 ≤ m) (hi : Function.Injective (cut A I * U).mulVec)
    (hw : ∀ i, 0 < w i) : 0 < ∑ i ∈ I, w i := by
  have ht := LinearMap.finrank_le_finrank_of_injective (f := (cut A I * U).mulVecLin) hi
  rw [Module.finrank_pi,Module.finrank_pi,Fintype.card_fin,Fintype.card_coe] at ht
  exact sum_pos (fun i _ => hw i) (card_pos.mp (hm.trans ht))

variable [DecidableEq ι] {K L : Finset ι}

theorem replace (ho : Obstructed A w) (hc : I.card = r)
    (hl : L ⊆ I) (hk : K ⊆ Iᶜ) (he : K.card = L.card) :
    ∃ x : Fin r → ℝ, x ≠ 0 ∧ gap A w I x + (∑ i ∈ K, ((A *ᵥ x) i)^2) ≤
      ∑ i ∈ L, ((A *ᵥ x) i)^2 := by
  have hd : Disjoint (I \ L) K := by
    refine disjoint_left.mpr fun i hi h => ?_
    exact (mem_compl.mp (hk h)) (mem_sdiff.mp hi).1
  have hn : ((I \ L) ∪ K).card = r := by
    rw [card_union_of_disjoint hd,he,card_sdiff_add_card_eq_card hl,hc]
  obtain ⟨x,hx,hg⟩ := ho _ hn
  refine ⟨x,hx,?_⟩
  rw [gap,sum_union hd] at hg
  rw [gap,← sum_sdiff hl]
  linarith only [hg]

theorem rank_lt (hm : 1 ≤ m) (hs : Weighted m)
    (ha : Function.Injective A.mulVec) (hw : ∀ i, 0 < w i) (ht : ∑ i, w i < 1)
    (ho : Obstructed A w) (hc : I.card = r) (hi : Wins A w I)
    (hu : Function.Injective U.mulVec) (hz : ∀ z, gap A w I (U *ᵥ z) = 0) :
    m < (cut A Iᶜ).rank := by
  by_contra! hn
  have ht' (i) : w i < 1 :=
    (single_le_sum (f := w) (fun j _ => (hw j).le) (mem_univ i)).trans_lt ht
  have h₁ (z) (h : z ≠ 0) : 0 < head A w I (U *ᵥ z) :=
    head_pos ha hw ht' hi (fun he => h (hu (he.trans U.mulVec_zero.symm)))
  have h₂ (z) (h : z ≠ 0) : 0 < tail A w I (U *ᵥ z) := by
    have he := hz z
    rw [diff,sub_eq_zero] at he
    exact (h₁ z h).trans_eq he
  have hI := full_of_sum (I := I) (A := A) (U := U) (f := fun i => 1-w i) h₁
  have hJ := full_of_sum (I := Iᶜ) (A := A) (U := U) (f := w) h₂
  have he := mass_pos hm hI hw
  have hd := mass_pos hm hJ hw
  have hb : (∑ i ∈ Iᶜ, w i) + ∑ i ∈ I, w i < 1 := by
    rw [add_comm,sum_add_sum_compl]
    exact ht
  obtain ⟨K,hK,hk,h₃⟩ := outside hs hJ hn hw hd
  obtain ⟨L,hL,hl,h₄⟩ := inside hs hI hz hw ht' he
  obtain ⟨x,hx,hg⟩ := replace ho hc hL hK (hk.trans hl.symm)
  obtain ⟨y,hy,h₅,h₆⟩ := h₄ x
  exact impossible ha hw ht' hi hd ((lt_add_of_pos_right _ he).trans hb) hb
    (sum_nonneg (fun _ _ => sq_nonneg _)) hx (h₃ x) hy h₅ h₆ hg

theorem extremal {n : ℕ} {B : Frame n r} {v : Fin n → ℝ} {J : Finset (Fin n)}
    (he : Extremal B v) (hc : J.card = r) (hi : Wins B v J) (hm : 1 ≤ m) (hl : m < r)
    (hu : Function.Injective U.mulVec) (hz : ∀ z, gap B v J (U *ᵥ z) = 0) :
    m < (cut B Jᶜ).rank :=
  rank_lt hm (he.smaller m hm hl) he.minimum.full he.minimum.pos he.budget
    he.minimum.lost hc hi hu hz

end RA18.Weight.Saturated
