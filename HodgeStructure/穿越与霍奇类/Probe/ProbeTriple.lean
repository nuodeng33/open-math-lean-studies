import ProbeShape

noncomputable section
namespace ThreeTests
open Matrix
open scoped ComplexOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem diagonalOnly {X : Sq ι} (w : ι → ℕ) (hw : Function.Injective w)
    (hI : blind 1 X) (hD : blind (second w) X) :
    X = diagonal (fun i => X i i) := by
  ext i j
  by_cases hh : i = j
  · subst j
    simp
  have hu : X i j = X j i := by simpa using hI i j
  have hv : (w i + 1:ℂ) * X i j = (w j + 1:ℂ) * X i j := by
    simpa only [second,diagonal_mul,hu] using hD i j
  have hn : (w i + 1 : ℂ) - (w j + 1) ≠ 0 := by
    apply sub_ne_zero.mpr
    exact fun e => hw.ne hh (Nat.cast_injective (add_right_cancel e))
  have hz := (mul_eq_zero.mp (show ((w i + 1:ℂ)-(w j + 1))*X i j = 0 by
      rw [sub_mul,hv,sub_self])).resolve_left hn
  simpa [hh] using hz

theorem thirdKills {a b c : ι} (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b)
    (x : ι → ℂ) (h : blind (third a b) (diagonal x)) :
    x = 0 := by
  have H (i j : ι) : third a b i j*x j = third a b j i*x i := by
    simpa [mul_diagonal] using h i j
  have hconst (i : ι) : x i = x c := by
    by_cases he : c = i
    · rw [he]
    have hm := fromOther hca hcb he
    simpa [hm.1,hm.2] using H c i
  have hh := H a b
  rw [(pairEdge hab).1,(pairEdge hab).2,hconst a,hconst b,← sub_eq_zero,← sub_mul] at hh
  have hn : ((1:ℂ)+Complex.I)-(1-Complex.I) ≠ 0 := by
    rw [show ((1:ℂ)+Complex.I)-(1-Complex.I) = 2*Complex.I by ring]
    exact mul_ne_zero (by norm_num) Complex.I_ne_zero
  have hz := (mul_eq_zero.mp hh).resolve_left hn
  funext i
  exact (hconst i).trans hz

theorem triple {a b c : ι} (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b)
    (w : ι → ℕ) (hw : Function.Injective w) (X : Sq ι) (hI : blind 1 X)
    (hD : blind (second w) X) (hR : blind (third a b) X) : X = 0 := by
  have he := diagonalOnly w hw hI hD
  rw [he] at hR
  rw [he,thirdKills hab hca hcb _ hR]
  exact Matrix.diagonal_zero

end ThreeTests
