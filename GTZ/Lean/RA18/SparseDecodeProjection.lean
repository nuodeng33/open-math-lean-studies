module

public import RA18.ExcessTest
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A fixed support gives a convex set of admissible diagonal prices. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Decoder
open Matrix Finset Universal
open scoped Classical
variable {ι : Type} [Fintype ι] {r m : ℕ}
    {A : Matrix ι (Fin r) ℝ} {w : ι → ℝ} {S : Finset ι} {U : Matrix ι (Fin r) ℝ}
    {f c : ι → ℝ}


/-- Quadratic domination on a coordinate set for the orthogonal projection
onto the column space of U. The least possible norm of c is attained at
the projection of f. -/
def Allows (U : Matrix ι (Fin r) ℝ) (S : Finset ι) (w : ι → ℝ) : Prop :=
  ∀ f c : ι → ℝ, (∀ i ∉ S, f i = 0) →
    (∀ x : Fin r → ℝ, ∑ i, (f i - c i) * (U *ᵥ x) i = 0) →
      (∑ i, w i * f i ^ 2) ≤ sq c

theorem allows (ha : Function.Injective A.mulVec) (hw : ∀ i, 0 < w i)
    (hc : S.card = r) (hi : Wins A w S) : Allows (scaled A w) S w := by
  intro f c hf he
  by_contra! hl
  have hn : f ≠ 0 := by
    intro h
    simp only [h,Pi.zero_apply,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
      mul_zero,sum_const_zero] at hl
    exact hl.not_ge (sq_nonnegative c)
  have ht : Excess.Test A w S f c := ⟨hf,hn,he,hl.le⟩
  obtain ⟨x,_,hx,hc',hv⟩ := ht.exact_fit hc ha hw hi
  have hp (i : ι) (h : i ∈ S) : ((A *ᵥ x) i)^2 = w i * f i ^ 2 := by
    have hh := congrFun hc' i
    rw [scaled_apply,hv i h] at hh
    have hh' : (A *ᵥ x) i = Real.sqrt (w i) * f i := by
      apply mul_left_cancel₀ (Real.sqrt_pos.mpr (hw i)).ne'
      rw [hh,← mul_assoc,Real.mul_self_sqrt (hw i).le]
    rw [hh',mul_pow,Real.sq_sqrt (hw i).le]
  rw [gap,sum_congr rfl hp,← scaled_sq A hw,hc'] at hx
  have hq := sum_subset (f := fun i => w i * f i ^ 2)
    (subset_univ S) (fun i _ h => by simp [hf i h])
  exact hl.ne ((sub_eq_zero.mp hx).symm.trans hq)

theorem allows_combo {u v : ι → ℝ} (hu : Allows U S u) (hv : Allows U S v)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
    Allows U S (a • u + b • v) := by
  intro f c hf hc
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,mul_assoc,
    sum_add_distrib,← mul_sum]
  refine (add_le_add (mul_le_mul_of_nonneg_left (hu f c hf hc) ha)
    (mul_le_mul_of_nonneg_left (hv f c hf hc) hb)).trans_eq ?_
  rw [← add_mul,hab,one_mul]

theorem equality (ha : Allows U S w)
    (hf : ∀ i ∉ S, f i = 0) (hc : ∀ x : Fin r → ℝ, ∑ i, (f i - c i) * (U *ᵥ x) i = 0)
    (he : (∑ i, w i * f i ^ 2) = sq c) {j : ι} (hj : j ∈ S) :
    w j * f j = c j := by
  have line (t : ℝ) : 0 ≤ 1 - w j + 2*t*(c j - w j * f j) := by
    let e : ι → ℝ := Pi.single j 1
    have hh := ha (e + t • f) (e + t • c) (by
      intro i hi
      have hij : i ≠ j := fun h => hi (h.symm ▸ hj)
      simp [e,hij,hf i hi]) (by
      intro x
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_sub_add_left_eq_sub,
        ← mul_sub,mul_assoc,← mul_sum,hc,mul_zero])
    have heq : sq (e + t • c) - (∑ i, w i * (e + t • f) i ^ 2) =
        (∑ i, e i * (1-w i + 2*t*(c i - w i * f i))) +
          t^2*(sq c - (∑ i, w i * f i ^ 2)) := by
      simp only [sq,← sum_sub_distrib,mul_sum,← sum_add_distrib,
        Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      refine sum_congr rfl fun i _ => ?_
      by_cases h : i=j
      · subst i; simp [e]; ring
      simp [e,h]; ring
    rw [he,sub_self,mul_zero,add_zero] at heq
    have : 0 ≤ ∑ i, e i * (1-w i + 2*t*(c i - w i * f i)) :=
      (sub_nonneg.mpr hh).trans_eq heq
    simpa [e,Pi.single_apply] using this
  by_contra hn
  have h := line ((w j - 2)/(2*(c j - w j * f j)))
  have hv : 2*((w j - 2)/(2*(c j - w j * f j)))*(c j - w j * f j) =
      w j - 2 := by field_simp [(sub_ne_zero.mpr (Ne.symm hn))]
  linarith only [h,hv]

end RA18.Weight.Decoder
