import KSFullFrame

namespace KSFull
open Finset

/-- Rank-eight projection obtained by subtracting exactly one direction.
The vector pos is the only extra observable tensor used beyond qRead. -/
def omitPos (d : ℚ) : QMat →ₗ[ℚ] QMat where
  toFun A := decoded A - (pairing (pos d) A / d) • pos d
  map_add' := by
    intro A B
    simp only [map_add,pairRight,add_div,add_smul]
    abel
  map_smul' := by
    intro t A
    simp only [map_smul,pairScaleRight,RingHom.id_apply,smul_sub,mul_div_assoc,smul_smul]

theorem omitPosApply (d : ℚ) (A : QMat) :
    omitPos d A = decoded A - (pairing (pos d) A / d) • pos d := rfl

theorem posGone {d : ℚ} (hd : d ≠ 0) : omitPos d (pos d) = 0 := by
  rw [omitPosApply,decode,qprojPos,pairPos,div_self hd,one_smul,sub_self]

theorem eV_fixed (d : ℚ) (i : Fin 8) : omitPos d (eV d i) = eV d i := by
  rw [omitPosApply,decode,qprojV,pairVPos,zero_div,zero_smul,sub_zero]

theorem changePair {d : ℚ} (hd : d ≠ 0) (x y : QMat) (u v : ℚ) :
    ((((d+1)/2)*u+((d-1)/2)*v)/d) • (((d+1)/2) • x + ((d-1)/2) • y)
   +((((d-1)/2)*u+((d+1)/2)*v)/ -d) • (((d-1)/2) • x + ((d+1)/2) • y) =
     u • x - v • y := by
  simp only [smul_add,smul_smul]
  rw [add_add_add_comm,←add_smul,←add_smul]
  conv_rhs => rw [sub_eq_add_neg,←neg_smul]
  congr 2 <;> field_simp <;> ring

theorem posSplit {d : ℚ} (hd : d ≠ 0) (A : QMat) :
    (pairing (pos d) A / d) • pos d + (pairing (companion d) A / -d) • companion d =
      pairing (eqAxis 0) A • eqAxis 0 - pairing (eqAxis 3) A • eqAxis 3 := by
  simp only [pos,companion,pairAdd,pairScale]
  exact changePair hd _ _ _ _

theorem nineSum (f : Axis → QMat) :
    (∑ i, f i) = f 0 + f 3 + ∑ i : Fin 7, f (keep i) := by
  simp [keep, Fin.sum_univ_succ]
  abel

theorem nineSplit (A : QMat) :
    decoded A = pairing (eqAxis 0) A • eqAxis 0 - pairing (eqAxis 3) A • eqAxis 3 +
     ∑ i : Fin 7, (pairing (eqAxis (keep i)) A / (eps (keep i):ℚ)) • eqAxis (keep i) := by
  rw [decodePlane]
  have h : eps 0 = 1 ∧ eps 3 = -1 := by decide +kernel
  have k (i : Axis) : pairing (eqAxis i) A / (eps i:ℚ) =
      (eps i:ℚ) * pairing (eqAxis i) A := by
    have q : (eps i:ℚ) * eps i = 1 := by exact_mod_cast epsSq i
    have hn : (eps i:ℚ) ≠ 0 := by intro hn; rw [hn] at q; norm_num at q
    rw [div_eq_iff hn, mul_comm, ←mul_assoc, q, one_mul]
  rw [nineSum]
  simp only [k,h.1,h.2,Int.cast_neg,Int.cast_one,one_mul,neg_mul,neg_smul,sub_eq_add_neg]

theorem eightSplit {d : ℚ} (hd : d ≠ 0) (A : QMat) :
    omitPos d A = ∑ i, (pairing (eV d i) A / nuV d i) • eV d i := by
  rw [omitPosApply,nineSplit,←posSplit hd]
  conv_rhs => rw [Fin.sum_univ_succ]
  simp only [eV,nuV,Fin.cons_zero,Fin.cons_succ,Function.comp_apply]
  abel

theorem weightedFixed (d : ℚ) (v : Fin 8 → ℚ) :
    omitPos d (∑ i, v i • eV d i) = ∑ i, v i • eV d i := by
  rw [map_sum]
  simp only [map_smul,eV_fixed]

theorem eightProjection {d : ℚ} (hd : d ≠ 0) (A : QMat) :
    omitPos d (omitPos d A) = omitPos d A := by
  rw [eightSplit hd A,weightedFixed]

theorem eightRange {d : ℚ} (hd : d ≠ 0) (A : QMat) :
    A ∈ LinearMap.range (omitPos d) ↔ ∃ v : Fin 8 → ℚ, A = ∑ i, v i • eV d i := by
  constructor
  · rintro ⟨B,rfl⟩
    exact ⟨_,eightSplit hd B⟩
  · rintro ⟨v,rfl⟩
    exact ⟨_,weightedFixed _ _⟩

theorem weightedInverse {d : ℚ} (hd : d ≠ 0) (v : Fin 8 → ℚ) (j : Fin 8) :
    pairing (eV d j) (∑ i, v i • eV d i) / nuV d j = v j := by
  have h : pairing (eV d j) (∑ i, v i • eV d i) =
             ∑ i, v i * pairing (eV d j) (eV d i) := by
    simp only [pairing,mul_sum,mul_smul_comm,Matrix.trace_sum,Matrix.trace_smul,
      smul_eq_mul,div_eq_mul_inv,sum_mul,mul_assoc]
  simp only [h,pairV,mul_ite,mul_zero,sum_ite_eq,mem_univ,ite_true,mul_div_cancel_right₀ _ (nuV_ne hd j)]

theorem independentE {d : ℚ} (hd : d ≠ 0) (v w : Fin 8 → ℚ)
    (h : (∑ i, v i • eV d i) = ∑ i, w i • eV d i) : v = w := by
  funext j
  rw [←weightedInverse hd v j,h,weightedInverse hd w j]

end KSFull
