module

public import RA18.ComplementSpace
public import RA18.SparseSplitForm
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Signed difference of slack forms. Complementing a winning set
amounts to interpolating on its coordinates. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight
open Matrix Finset
variable {ι : Type} [Fintype ι] {r s n : ℕ}
    {A : Matrix ι (Fin r) ℝ} {B : Matrix ι (Fin s) ℝ} {w : ι → ℝ}

variable [DecidableEq ι] {S : Finset ι}

theorem gap_parts (hw : ∀ i, 0 < w i) (ht : ∀ i, w i < 1)
    (S : Finset ι) (x : Fin r → ℝ) :
    gap A w S x = (∑ i ∈ S, headPart w (A *ᵥ x) i ^ 2) -
      ∑ i ∈ Sᶜ, tailPart w (A *ᵥ x) i ^ 2 := by
  have hh (i) : headPart w (A *ᵥ x) i ^ 2 =
      ((A *ᵥ x) i)^2 - w i * ((A *ᵥ x) i)^2 := by
    rw [headPart,mul_pow,Real.sq_sqrt (sub_nonneg.mpr (ht i).le)]
    ring
  have hu (i) : tailPart w (A *ᵥ x) i ^ 2 = w i * ((A *ᵥ x) i)^2 := by
    rw [tailPart,mul_pow,Real.sq_sqrt (hw i).le]
  simp_rw [hh,hu]
  rw [sum_sub_distrib,sub_sub, sum_add_sum_compl]
  rfl

omit [Fintype ι] [DecidableEq ι] in
theorem cross_terms (w a b : ι → ℝ) (i : ι) :
    tailPart w a i * headPart w b i = headPart w a i * tailPart w b i := by
  unfold headPart tailPart
  ring

theorem Paired.identity (hh : Paired A B w) (hw : ∀ i, 0 < w i) (ht : ∀ i, w i < 1)
    (S : Finset ι) (x : Fin r → ℝ) (y : Fin s → ℝ) :
    gap A w S x - gap B w Sᶜ y =
      (∑ i ∈ S, (headPart w (A *ᵥ x) i + tailPart w (B *ᵥ y) i)^2) -
      ∑ i ∈ Sᶜ, (tailPart w (A *ᵥ x) i - headPart w (B *ᵥ y) i)^2 := by
  rw [gap_parts hw ht,gap_parts hw ht,compl_compl]
  have he := hh x y
  rw [← sum_add_sum_compl S] at he
  simp_rw [add_sq,sub_sq,mul_assoc (2:ℝ),cross_terms,sum_add_distrib,sum_sub_distrib,← mul_sum]
  linarith only [he]

omit [DecidableEq ι] in
theorem Wins.interpolate (hb : Function.Injective B.mulVec) (hw : ∀ i, 0 < w i)
    (hc : S.card = s) (hh : Wins B w S) :
    Function.Surjective (cut B S).mulVec := by
  have hj : Function.Injective (cut B S).mulVecLin := by
    intro y z hey
    simp only [mulVecLin_apply] at hey
    by_contra hn
    have hp := cost_pos hb hw (sub_ne_zero.mpr hn)
    have he : cut B S *ᵥ (y-z) = 0 := by rw [mulVec_sub,hey,sub_self]
    have hz := hh (y-z)
    have hs : (∑ i ∈ S, ((B *ᵥ (y-z)) i)^2) = 0 := by
      refine sum_eq_zero fun i hi => ?_
      exact sq_eq_zero_iff.mpr (congrFun he ⟨i,hi⟩)
    exact hp.not_ge (hz.trans_eq hs)
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
    rw [Module.finrank_pi,Module.finrank_pi,Fintype.card_fin,Fintype.card_coe,hc])).mp hj


theorem Paired.matching (hh : Paired A B w) (hb : Function.Injective B.mulVec)
    (hw : ∀ i, 0 < w i) (ht : ∀ i, w i < 1)
    (hc : (Sᶜ : Finset ι).card = s) (h : Wins B w Sᶜ) (x : Fin r → ℝ) :
    ∃ y : Fin s → ℝ,
      (∀ i ∈ Sᶜ, tailPart w (A *ᵥ x) i = headPart w (B *ᵥ y) i) ∧
      gap A w S x = gap B w Sᶜ y +
        ∑ i ∈ S, (headPart w (A *ᵥ x) i + tailPart w (B *ᵥ y) i)^2 := by
  obtain ⟨y,hy⟩ := h.interpolate hb hw hc
    (fun i => tailPart w (A *ᵥ x) i.val / Real.sqrt (1-w i.val))
  have he : ∀ i ∈ Sᶜ, tailPart w (A *ᵥ x) i = headPart w (B *ᵥ y) i := by
    intro i hi
    have hy' : (B *ᵥ y) i = tailPart w (A *ᵥ x) i / Real.sqrt (1-w i) := congrFun hy ⟨i,hi⟩
    rw [headPart,hy']
    exact (mul_div_cancel₀ _ (Real.sqrt_pos.mpr (sub_pos.mpr (ht i))).ne').symm
  refine ⟨y,he,?_⟩
  have hf := hh.identity hw ht S x y
  rw [sum_eq_zero (s := Sᶜ) (fun i hi => by rw [he i hi,sub_self,zero_pow (by decide : 2 ≠ 0)]),
    sub_zero] at hf
  exact sub_eq_iff_eq_add'.mp hf

theorem Paired.win (hh : Paired A B w) (hb : Function.Injective B.mulVec)
    (hw : ∀ i, 0 < w i) (ht : ∀ i, w i < 1)
    (hc : (Sᶜ : Finset ι).card = s) (h : Wins B w Sᶜ) :
    Wins A w S := by
  intro x
  obtain ⟨y,_,he⟩ := hh.matching hb hw ht hc h x
  apply sub_nonneg.mp
  change 0 ≤ gap A w S x
  rw [he]
  exact add_nonneg (sub_nonneg.mpr (h y)) (sum_nonneg fun _ _ => sq_nonneg _)

theorem Paired.win_iff (hh : Paired A B w) (ha : Function.Injective A.mulVec)
    (hb : Function.Injective B.mulVec) (hw : ∀ i, 0 < w i) (ht : ∀ i, w i < 1)
    (hs : S.card=r) (hc : (Sᶜ : Finset ι).card=s) :
    Wins A w S ↔ Wins B w Sᶜ := by
  refine ⟨fun h => ?_,hh.win hb hw ht hc⟩
  exact hh.flip.win ha hw ht (by rwa [compl_compl]) (by rwa [compl_compl])

end RA18.Weight
