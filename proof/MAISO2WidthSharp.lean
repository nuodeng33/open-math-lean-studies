module

public import MAISO2Width

@[expose] public section

/-! Sharpness for all three phases. The extremal interval reaches B.
All formulas include their transition points; the equalities below
identify both boundary values. -/
open Set MeasureTheory Filter
open scoped BigOperators Classical Topology
namespace MAIS.O2.Scalar
noncomputable section
open MAIS.O2.Radius MAIS.O2.Sparse

variable {x y t a c δ B : ℝ}

theorem low_sharp (hb : 0 < B) (hd : 0 ≤ δ) (hl : δ ≤ cut B) :
    let d := lowWidth B δ
    0 ≤ d ∧ d ≤ 2*B ∧ Fits (B-d) B δ := by
  let d := lowWidth B δ
  have hn : 0 ≤ d := by unfold d lowWidth; positivity
  have he : d*(1+δ)^2 = 4*(1+B)*δ := div_mul_cancel₀ _ (by positivity)
  refine ⟨hn,?_,?_⟩
  · rw [lowWidth,div_le_iff₀ (by positivity : 0 < (1+δ)^2)]
    nlinarith [(cut_lt hb),mul_nonneg hb.le (sq_nonneg δ)]
  · intro t _
    change (t-(B-d))*(B-t) ≤ δ*(B-(B-d))*(1+|t|)
    have hs := sq_nonneg (2*(B-t)-(1+δ)*d)
    have hu := mul_le_mul_of_nonneg_left (le_abs_self t) (mul_nonneg hd hn)
    linarith only [hs,hu,congrArg (fun x => d*x) he]

theorem high_sharp (hb : 0 < B) (hl : cut B ≤ δ) (hh : δ ≤ B/2) :
    let d := highWidth B δ
    0 ≤ d ∧ d ≤ 2*B ∧ Fits (B-d) B δ := by
  have hd := (cut_pos hb).trans_le hl
  have hp : 0 < B-δ := by linarith
  let d := highWidth B δ
  have hn : 0 ≤ d := by unfold d highWidth; positivity
  have he : d*(B-δ) = B^2 := div_mul_cancel₀ _ hp.ne'
  have hle : d ≤ 2*B := by apply le_of_mul_le_mul_right _ hp; nlinarith
  have hu : 2*B ≤ d*(1+δ) := by
    have h := (div_le_iff₀ (by positivity : 0 < B+2)).mp hl
    apply le_of_mul_le_mul_right _ hp
    linarith only [congrArg (fun x => x*(1+δ)) he,mul_le_mul_of_nonneg_left h hb.le]
  refine ⟨hn,hle,?_⟩
  intro t _
  change (t-(B-d))*(B-t) ≤ δ*(B-(B-d))*(1+|t|)
  rcases le_total 0 t with ht|ht
  · rw [abs_of_nonneg ht]
    linarith only [he,sq_nonneg t,mul_le_mul_of_nonneg_right hu ht]
  · rw [abs_of_nonpos ht]
    linarith only [he,sq_nonneg t,mul_le_mul_of_nonpos_right hle ht,
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hd.le hn) ht]

theorem large_sharp (hb : 0 < B) (hl : B/2 ≤ δ) : Fits (-B) B δ := by
  intro t _
  have hh := mul_nonneg (show 0 ≤ δ*(B- -B) from mul_nonneg (by linarith) (by linarith))
    (abs_nonneg t)
  nlinarith [sq_nonneg t,mul_le_mul_of_nonneg_right hl hb.le]

theorem width_sharp (hb : 0 < B) (hd : 0 ≤ δ) :
    0 ≤ width B δ ∧ width B δ ≤ 2*B ∧ Fits (B-width B δ) B δ := by
  unfold width
  split
  · exact low_sharp hb hd ‹_›
  · split
    · exact high_sharp hb (le_of_not_ge ‹_›) (le_of_lt ‹_›)
    · rw [show B-2*B = -B by ring]
      exact ⟨by linarith,le_rfl,large_sharp hb (le_of_not_gt ‹_›)⟩

theorem width_cut (hb : 0 < B) : lowWidth B (cut B) = highWidth B (cut B) := by
  have h : 0 < B-cut B := by linarith [cut_lt hb]
  have hh := cut_pos hb
  rw [lowWidth,highWidth,div_eq_div_iff (by positivity) h.ne',cut]
  field_simp
  ring

theorem width_large (hb : 0 < B) (hd : B/2 ≤ δ) : width B δ = 2*B := by
  rw [width,if_neg ((cut_lt hb).trans_le hd).not_ge,if_neg hd.not_gt]

#print axioms width_sharp
#print axioms width_cut
#print axioms width_large

end
end MAIS.O2.Scalar
