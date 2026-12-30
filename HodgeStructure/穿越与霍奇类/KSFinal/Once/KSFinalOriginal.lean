import KSFinalTranspose

namespace KSFinal
noncomputable section
open Forms KSFull
namespace Actual

local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)


theorem source_skew {d : ℚ} (hd : d ≠ 0) (a : ℚ) (i j k l : KSFull.C) :
    source d a j i k l = -source d a i j k l := by
  have hh := fun m => Forms.skew_axis χ skew ((system hd).E m)
      ((adjoint_fixed χ skew _).mpr (compatible hd m))
  have he : ∀ m, marked (system hd) χ m j i k l = -marked (system hd) χ m i j k l := by
    intro m
    simp only [marked,Pi.smul_apply,Forms.skew_half _ (hh m) i j k l,smul_neg]
  have hp : packet (system hd) χ j i k l = -packet (system hd) χ i j k l := by
    have hh' : packet (system hd) χ = ∑ m, marked (system hd) χ m := rfl
    simp only [hh',Finset.sum_apply,he,Finset.sum_neg_distrib]
  have ht : covariant (pos d) d = marked (system hd) χ 0 := (marked_eq hd 0).symm
  simp only [source,ht,← packet_measured hd,Pi.add_apply,Pi.smul_apply,hp,he,smul_neg,neg_add]

def halfPart (x : QMat) : QMat := (2:ℚ)⁻¹ • KSClifford.part actual.χ actual.dual x

/-- No unmarked axis or eight-plane projection is used in this formula. -/
def ordinary (B : TraceFrame multiplicity (tr ℚ KSFull.C) 4)
    (w : QMat) (d a : ℚ) (ω : Fourth ℚ KSFull.C) (x : QMat) : QMat :=
  let y := halfPart x
  let z := lineMask w d (KSClifford.observe ω actual.dual y + (4-2*a) • y)
  (6:ℚ)⁻¹ • ∑ i, (B.w i).transpose * z * (B.b i).transpose

theorem average_transpose (B : TraceFrame multiplicity (tr ℚ KSFull.C) 4) (x : QMat) :
    ((48:ℚ)⁻¹ • B.average x).transpose =
      (6:ℚ)⁻¹ • ∑ i, (B.w i).transpose * x.transpose * (B.b i).transpose := by
  have h1 : tr ℚ KSFull.C 1 = 32 := by
    change Matrix.trace (1 : QMat) = _
    rw [Matrix.trace_one]
    norm_num [KSFull.C]
  rw [TraceFrame.average_val,h1,smul_smul,Matrix.transpose_smul,Matrix.transpose_sum]
  norm_num
  simp only [Matrix.mul_assoc]

theorem ordinary_eq (B : TraceFrame multiplicity (tr ℚ KSFull.C) 4)
    {d : ℚ} (hd : d ≠ 0) (a : ℚ) (x : QMat) :
    ordinary B (pos d) d a (source d a) x = omitPos d x := by
  have h := congrArg (fun T : Module.End ℚ QMat => (T x.transpose).transpose)
    (once_rational B hd a)
  change (oneRead χ skew B (pos d).transpose d a (source d a) x.transpose).transpose =
    (omitPos d x.transpose.transpose).transpose.transpose at h
  rw [Matrix.transpose_transpose,Matrix.transpose_transpose,oneRead_val,average_transpose] at h
  simp only [line_transpose,Matrix.transpose_add,Matrix.transpose_smul,
    measure_transpose χ skew _ (source_skew hd a),mask_transpose] at h
  exact h

theorem ordinary_original (B : TraceFrame multiplicity (tr ℚ KSFull.C) 4)
    {d : ℚ} (hd : d ≠ 0) (x : QMat) :
    ordinary B (pos d) d 1 observedQ x = omitPos d x := by
  simpa only [source,sub_self,zero_smul,add_zero] using ordinary_eq B hd 1 x

end Actual

end
end KSFinal
