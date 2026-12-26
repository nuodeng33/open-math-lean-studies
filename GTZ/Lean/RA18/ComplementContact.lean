module

public import RA18.ComplementIdentity
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Every null direction at a winning set has a complementary null
direction with exactly the same zero labels, and conversely. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight
open Matrix Finset
variable {ι : Type} [Fintype ι] {r s n : ℕ}
    {A : Matrix ι (Fin r) ℝ} {B : Matrix ι (Fin s) ℝ} {w : ι → ℝ}

variable [DecidableEq ι] {S : Finset ι}

theorem Paired.zero (hh : Paired A B w) (ha : Function.Injective A.mulVec)
    (hb : Function.Injective B.mulVec) (hw : ∀ i, 0 < w i) (ht : ∀ i, w i < 1)
    (hc : (Sᶜ : Finset ι).card = s) (h : Wins B w Sᶜ)
    {x : Fin r → ℝ} (hx : x ≠ 0) (hz : gap A w S x = 0) :
    ∃ y : Fin s → ℝ, y ≠ 0 ∧ gap B w Sᶜ y = 0 ∧
      (∀ i, (A *ᵥ x) i = 0 ↔ (B *ᵥ y) i = 0) ∧
      (∀ i ∈ S, headPart w (A *ᵥ x) i = -tailPart w (B *ᵥ y) i) ∧
      (∀ i ∈ Sᶜ, tailPart w (A *ᵥ x) i = headPart w (B *ᵥ y) i) := by
  obtain ⟨y,he,hg⟩ := hh.matching hb hw ht hc h x
  have hu : 0 ≤ gap B w Sᶜ y := sub_nonneg.mpr (h y)
  let f := fun i => (headPart w (A *ᵥ x) i + tailPart w (B *ᵥ y) i)^2
  have hs : 0 ≤ ∑ i ∈ S, f i := sum_nonneg fun _ _ => sq_nonneg _
  change gap A w S x = gap B w Sᶜ y + ∑ i ∈ S, f i at hg
  have hs' : ∀ i ∈ S, headPart w (A *ᵥ x) i = -tailPart w (B *ᵥ y) i := by
    intro i hi
    have hp := single_le_sum (s := S) (f := f) (fun j _ => sq_nonneg _) hi
    have hz' : f i = 0 := le_antisymm (by linarith only [hp,hu,hz,hg]) (sq_nonneg _)
    exact eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp hz')
  have he' (i) : (A *ᵥ x) i = 0 ↔ (B *ᵥ y) i = 0 := by
    have h₁ := (Real.sqrt_pos.mpr (hw i)).ne'
    have h₂ := (Real.sqrt_pos.mpr (sub_pos.mpr (ht i))).ne'
    by_cases hi : i ∈ S
    · have hh' := congrArg (fun z : ℝ => z = 0) (hs' i hi)
      simpa only [headPart,tailPart,mul_eq_zero,neg_eq_zero,h₁,h₂,false_or,eq_iff_iff] using hh'
    have hh' := congrArg (fun z : ℝ => z = 0) (he i (mem_compl.mpr hi))
    simpa only [headPart,tailPart,mul_eq_zero,h₁,h₂,false_or,eq_iff_iff] using hh'
  refine ⟨y,?_,by linarith only [hs,hu,hz,hg],he',hs',he⟩
  intro hy
  apply hx
  apply ha
  rw [mulVec_zero]
  exact funext fun i => (he' i).mpr (by simp [hy])

theorem Paired.lost (hh : Paired A B w) (ha : Function.Injective A.mulVec)
    (hb : Function.Injective B.mulVec) (hw : ∀ i, 0 < w i) (ht : ∀ i, w i < 1)
    (hc : r+s=Fintype.card ι) (hl : Obstructed A w) : Obstructed B w := by
  intro J hj
  by_cases hw' : Wins B w J
  · obtain ⟨x,hx,hg⟩ := hl Jᶜ (by rw [card_compl,hj]; omega)
    have hJ : (Jᶜᶜ : Finset ι).card = s := by simpa using hj
    have hJ' : Wins B w Jᶜᶜ := by simpa using hw'
    have hz := le_antisymm hg (sub_nonneg.mpr (hh.win hb hw ht hJ hJ' x))
    obtain ⟨y,hy,he,_⟩ := hh.zero ha hb hw ht hJ hJ' hx hz
    exact ⟨y,hy,by simpa using he.le⟩
  unfold Wins at hw'
  push Not at hw'
  obtain ⟨y,hy⟩ := hw'
  refine ⟨y,?_,(sub_neg.mpr hy).le⟩
  rintro rfl
  simp at hy

end RA18.Weight
