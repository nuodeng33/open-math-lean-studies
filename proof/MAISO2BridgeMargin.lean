module

public import MAISO2MiddleLower

@[expose] public section

/-! For the narrow-regret branch there is an exact positive gap at
threshold zero. Every query has uniform regret slack on at least one
of the two reflected extremal pairs. -/
open Set MeasureTheory Filter
open scoped BigOperators Classical Topology
namespace MAIS.O2.Scalar
noncomputable section
open MAIS.O2.Radius MAIS.O2.Sparse

variable {x y t a c δ B : ℝ}

variable {r : ℝ}

theorem crossing_exists {u v : ℝ} (hr : 0 ≤ r) (h : -u*v ≤ r*|v-u|) :
    ∃ p ∈ Icc (0:ℝ) 1, scalarRegret u p ≤ r ∧ scalarRegret v p ≤ r := by
  rcases le_or_gt 0 u with hu|hu <;> rcases le_or_gt 0 v with hv|hv
  · exact ⟨1,by norm_num, by simpa [scalarRegret,max_eq_right hu] using hr,
      by simpa [scalarRegret,max_eq_right hv] using hr⟩
  · rcases eq_or_lt_of_le hu with e|h'
    · subst u
      exact ⟨0,by norm_num,by simpa [scalarRegret] using hr,
        by simpa [scalarRegret,max_eq_left hv.le] using hr⟩
    rw [abs_of_nonpos (by linarith : v-u ≤ 0)] at h
    obtain ⟨p,hp,hv',hu'⟩ := (shares_pos (δ:=r) hv h').mpr (by linarith)
    exact ⟨p,hp,hu',hv'⟩
  · rcases eq_or_lt_of_le hv with e|h'
    · subst v
      exact ⟨0,by norm_num,by simpa [scalarRegret,max_eq_left hu.le] using hr,
        by simpa [scalarRegret] using hr⟩
    rw [abs_of_nonneg (by linarith : 0 ≤ v-u)] at h
    exact (shares_pos hu h').mpr h
  · exact ⟨0,by norm_num,by simpa [scalarRegret,max_eq_left hu.le] using hr,
      by simpa [scalarRegret,max_eq_left hv.le] using hr⟩

theorem relaxed_pair (hr : 0 ≤ r) (h : -x*y ≤ r*(y-x)) (hxy : x ≤ y) (hpos : 0 ≤ x+y)
    (hac : |a|+|c| ≤ 1) (hs : 0 ≤ a*c) : Shares x y a c r := by
  apply crossing_exists hr
  rw [show a*y+c-(a*x+c) = a*(y-x) by ring,abs_mul,abs_of_nonneg (sub_nonneg.mpr hxy)]
  have ha : a^2 ≤ |a| := by
    rw [←sq_abs,sq]
    exact mul_le_of_le_one_right (abs_nonneg _) (by linarith [abs_nonneg c])
  linarith only [mul_nonneg hs hpos,sq_nonneg c,mul_le_mul_of_nonneg_left h (sq_nonneg a),
    mul_le_mul_of_nonneg_left ha (mul_nonneg hr (sub_nonneg.mpr hxy))]

theorem low_margin (hb : 0 < B) (hd : 0 < δ) (hc : δ < cut B) :
    let x := B-width B δ
    x < B ∧ 0 < x+B ∧ ∃ r : ℝ, 0 ≤ r ∧ r < δ ∧ -x*B ≤ r*(B-x) := by
  let x := B-width B δ
  have hw : width B δ = lowWidth B δ := if_pos hc.le
  have hlt := strict_gap hb hd.le (hc.trans (cut_lt hb))
  have hw' : 0 < width B δ := by rw [hw,lowWidth]; positivity
  have hx : x < B := sub_lt_self _ hw'
  have hp : 0 < x+B := by unfold x; linarith
  have h1 : 0 < B-(B+2)*δ := by
    have h := (lt_div_iff₀ (by positivity : 0 < B+2)).mp hc
    linarith
  have he : (δ*(B-x)+x*B)*(1+δ)^2 = (B-(B+2)*δ)^2 := by
    unfold x
    rw [hw,lowWidth]
    field_simp
    ring
  have hstrict : -x*B < δ*(B-x) := by
    apply lt_of_mul_lt_mul_right _ (sq_nonneg (1+δ))
    linarith only [he,sq_pos_of_pos h1]
  let r := max 0 ((-x*B)/(B-x))
  exact ⟨hx,hp,r,le_max_left _ _,max_lt hd ((div_lt_iff₀ (sub_pos.mpr hx)).mpr hstrict),
    (div_le_iff₀ (sub_pos.mpr hx)).mp (le_max_right _ _)⟩

#print axioms low_margin
#print axioms relaxed_pair

end
end MAIS.O2.Scalar
