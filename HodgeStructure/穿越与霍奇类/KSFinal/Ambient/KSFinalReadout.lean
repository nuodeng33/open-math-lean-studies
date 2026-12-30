import KSFinalApplied
import Mathlib.Tactic.LinearCombination

namespace KSFinal
noncomputable section
open Forms KSFull
namespace Actual

local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)


def covariant (x : QMat) (l : ℚ) : Fourth ℚ KSFull.C :=
  l⁻¹ • halfWedge (x*χ.val)

theorem marked_eq {d : ℚ} (hd : d ≠ 0) (i : Axis) :
    marked (system hd) χ i = covariant (axes d i) (weight d i) := by
  have he := compatible hd i
  rw [marked,← he]
  change _ • halfWedge ((axes d i).transpose.transpose * _) = _
  rw [Matrix.transpose_transpose]
  rfl

theorem mix {d : ℚ} (hd : d ≠ 0) (x y z w : ℚ) :
    d⁻¹*(((d+1)/2*x+(d-1)/2*y)*((d+1)/2*z+(d-1)/2*w)) +
      (-d)⁻¹*(((d-1)/2*x+(d+1)/2*y)*((d-1)/2*z+(d+1)/2*w)) = x*z-y*w := by
  field_simp
  ring

theorem rotation {d : ℚ} (hd : d ≠ 0) (a b c t : KSFull.C) :
    covariant (pos d) d a b c t + covariant (companion d) (-d) a b c t =
    covariant (eqAxis 0) 1 a b c t + covariant (eqAxis 3) (-1) a b c t := by
  simp only [covariant,pos,companion,add_mul,smul_mul_assoc,Pi.smul_apply,smul_eq_mul,
    halfWedge,Matrix.add_apply,Matrix.smul_apply,inv_one,inv_neg,neg_mul,one_mul]
  have hh := mix hd
  simp only [inv_neg,neg_mul] at hh
  have h1 := hh ((eqAxis 0*χ.val) a b) ((eqAxis 3*χ.val) a b)
    ((eqAxis 0*χ.val) c t) ((eqAxis 3*χ.val) c t)
  have h2 := hh ((eqAxis 0*χ.val) a c) ((eqAxis 3*χ.val) a c)
    ((eqAxis 0*χ.val) b t) ((eqAxis 3*χ.val) b t)
  have h3 := hh ((eqAxis 0*χ.val) a t) ((eqAxis 3*χ.val) a t)
    ((eqAxis 0*χ.val) b c) ((eqAxis 3*χ.val) b c)
  linear_combination h1 - h2 + h3

theorem axis_sum (f : Axis → ℚ) : (∑ i, f i) = f 0 + f 3 + ∑ i : Fin 7, f (keep i) := by
  simp [keep, Fin.sum_univ_succ]
  abel

theorem packet_measured {d : ℚ} (hd : d ≠ 0) :
    packet (system hd) χ = observedQ := by
  have h : packet (system hd) χ = ∑ i : Axis, covariant (axes d i) (weight d i) := by
    exact Finset.sum_congr rfl fun i _ => marked_eq hd i
  funext a b c t
  rw [h,actualOmega,KSClifford.System.omega]
  simp only [Finset.sum_apply]
  have hact (i : Axis) : (actual.ν i)⁻¹ * KSClifford.sq4 (actual.P i) a b c t =
      covariant (eqAxis i) (eps i) a b c t := rfl
  simp only [hact]
  conv_rhs => rw [axis_sum]
  conv_lhs => rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
  simp only [axes,weight,eV,nuV,Fin.cons_succ,Fin.cons_zero,Function.comp_apply,
    show eps 0 = 1 by decide,show eps 3 = -1 by decide,Int.cast_neg,Int.cast_one]
  rw [← add_assoc,rotation hd]

end Actual
end
end KSFinal
