module

public import LogRank.GraftBase
public import LogRank.PairBandCut

/-! A covariance cutoff pays for the rank of its discarded subspace. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.TemperFlow

open Finset Matrix Moment
open scoped Classical
variable {H Y : Type} [Fintype H] [Fintype Y] {m : ℕ} {k : ℝ}

def loss (P : Matrix H H ℝ) (S : Y → Matrix H (Fin m) ℝ) : ℝ :=
  avg univ fun i => Angle.mass (P * S i)

def keep (P : Matrix H H ℝ) (S : Y → Matrix H (Fin m) ℝ) (i : Y) :=
  (1-P) * S i

structure Trim (k : ℝ) (S : Y → Matrix H (Fin m) ℝ) (P : Matrix H H ℝ) : Prop where
  symm : Pᵀ = P
  idem : P * P = P
  short : Contractive P
  rest : Contractive (1-P)
  small : Angle.mass P / (Fintype.card H : ℝ) ≤ loss P S / k^4
  flat : Graft.Flat k (keep P S)
  thin : Graft.Thin S → Graft.Thin (keep P S)

private theorem gram_eval (S : Y → Matrix H (Fin m) ℝ) (x : H → ℝ) :
    PairBand.quad (gramMean S univ) x = avg univ (fun i => test (S i)ᵀ x) := by
  have he : gramMean S univ = ∑ j, covariance (fun y => (S y).col j) univ := by
    ext i j
    rw [gram_slice,Matrix.sum_apply]
  rw [PairBand.quad,he,Matrix.sum_mulVec,dotProduct_sum]
  simp only [covariance_test,← avg_sum]
  apply avg_congr
  intro i _
  simp only [test,dotProduct,sq,mulVec,col_apply,transpose_apply]
  simp only [mul_comm]

private theorem removed (S : Y → Matrix H (Fin m) ℝ) {P : Matrix H H ℝ}
    (h : PairBand.Ortho P) :
    (P * gramMean S univ).trace = loss P S := by
  obtain ⟨A,ha,he⟩ := Angle.root_exists (gram_psd S univ)
  have hg : A*Aᵀ = gramMean S univ := by rw [Angle.sym ha,he]
  rw [loss,← gram_test hg,Angle.mass,transpose_mul,← Matrix.mul_assoc,
    Matrix.mul_assoc P A,hg,h.symm,Matrix.trace_mul_comm (P * _) P,← Matrix.mul_assoc,h.sq]

theorem trim [Nonempty H] (hk : 2 ≤ k) (S : Y → Matrix H (Fin m) ℝ) :
    ∃ P : Matrix H H ℝ, Trim k S P := by
  have hk₀ : 0 < k := by linarith
  have hH : 0 < (Fintype.card H : ℝ) := by positivity
  obtain ⟨P,hp,hd,hf⟩ := PairBand.clip (gram_psd S univ)
    (show 0 < k^4 / (Fintype.card H : ℝ) by positivity)
  refine ⟨P,hp.symm,hp.sq,hp.short,hp.rest.short,?_,?_,?_⟩
  · rw [removed S hp,← hp.mass] at hd
    rw [le_div_iff₀ (by positivity)]
    apply le_trans _ hd
    exact le_of_eq (by ring)
  · intro x
    have hx := hf x
    rw [hp.rest.sandwich,gram_eval] at hx
    simpa only [keep,transpose_mul,hp.rest.symm,test,← mulVec_mulVec] using hx
  intro hs i c
  rw [keep,test,← mulVec_mulVec]
  exact (hp.rest.short _).trans (hs i c)

end LogRank.TemperFlow
