module

public import LogRank.RootSelectStable

/-! The selected subset controls all later contractions in the covariance coordinates it determines. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.RootSelect

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open StatePick Real BinaryGrowth Angle RootPrice
variable {t c s ε δ l : ℝ}

variable [Fintype I] [Fintype Z] {z : Matrix Y I ℝ} {S T : Finset Y}

omit [Fintype I] in
theorem restricted (S : Finset Y) (g : Y → ℝ) :
    PairLaw.mean (fun y : ↥S => g y) = Moment.avg S g := by
  rw [PairLaw.as_sum,Moment.avg,← Finset.sum_attach S,Fintype.card_coe]
  rfl

theorem read (D : Matrix Z I ℝ) (z : Matrix Y I ℝ) (S : Finset Y) :
    mass (D*(view z S).rt) = Moment.avg S (fun y => Moment.test D (z y)) := by
  simp_rw [Moment.test_cov]
  rw [← JointPick.dot_trace,mass,transpose_mul,← Matrix.mul_assoc,
    Matrix.trace_mul_comm _ Dᵀ,← Matrix.mul_assoc,← Matrix.mul_assoc]

def measure (z : Matrix Y I ℝ) (T : Finset Y) (D : Matrix Z I ℝ) (y : Y) :=
  Moment.test D (axis (view z T) *ᵥ z y)

theorem measured (z : Matrix Y I ℝ) (T S : Finset Y) (D : Matrix Z I ℝ) :
    Moment.avg S (measure z T D) = mass (D*(axis (view z T)*(view z S).rt)) := by
  rw [← Matrix.mul_assoc,read]
  unfold measure
  simp only [Moment.test,Matrix.mulVec_mulVec]

theorem Good.compare (h : Good z t T) (ht : 0 < t)
    (hz : Positive z T) (hs : S ⊆ T) (hn : S.Nonempty)
    (D : Matrix Z I ℝ) (hd : Moment.Contractive D) :
    Moment.avg T (measure z T D) ≤ 2 * Moment.avg S (measure z T D) +
      6 * value z T * (1 + log ((T.card:ℝ)/S.card)) / t := by
  let A := axis (view z T)
  let M := D * (A * (view z S).rt)
  let N := D * (A * (view z T).rt)
  have hb : mass (M-N) ≤ gap (view z T) (view z S) := by
    have hh := JointPick.mass_mul (a := 1) (D := D) (by simpa [Moment.opLE,Moment.Contractive] using hd)
      (A * ((view z S).rt - (view z T).rt))
    simpa only [gap,Matrix.mul_sub,one_pow,one_mul,M,N,A] using hh
  have hg := h.stable ht.le hz hs hn
  have he := near (0 : Matrix Z I ℝ) N M
  rw [zero_sub,zero_sub,show N-M = -(M-N) by abel] at he
  have neg (R : Matrix Z I ℝ) : mass (-R) = mass R := by
    simp only [mass_sum,Matrix.neg_apply,neg_sq]
  rw [neg,neg,neg] at he
  rw [measured,measured]
  change mass N ≤ 2*mass M + _
  rw [← sub_le_iff_le_add',le_div_iff₀ ht]
  change mass N ≤ 2*(mass M + mass (M-N)) at he
  linarith only [mul_le_mul_of_nonneg_left he ht.le,
    mul_le_mul_of_nonneg_left hb ht.le,hg]

end LogRank.RootSelect
