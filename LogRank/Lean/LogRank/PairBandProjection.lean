module

public import LogRank.PairBandGram

/-! Conditioning and every later quadratic test commute with orthogonal compression. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.PairBand

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real Moment JointPick PairLaw BinaryGrowth
variable {a b c p δ ε t α β μ : ℝ}

variable [Fintype Z] {P Q M : Matrix Z Z ℝ} {z : Matrix X Z ℝ}

structure Ortho (P : Matrix Z Z ℝ) : Prop where
  symm : Pᵀ = P
  sq : P*P = P

def send (P : Matrix Z Z ℝ) (z : Matrix X Z ℝ) : Matrix X Z ℝ :=
  Matrix.of fun i => P *ᵥ z i

theorem Ortho.short (h : Ortho P) : Contractive P :=
  Jet.proj_contractive h.symm h.sq

theorem Ortho.inner (h : Ortho P) (u v : Z → ℝ) :
    u ⬝ᵥ P *ᵥ v = (P *ᵥ u) ⬝ᵥ v := by
  rw [dotProduct_mulVec,← mulVec_transpose,h.symm]

theorem Ortho.test (h : Ortho P) (v : Z → ℝ) :
    Moment.test P v = quad P v := by rw [test_cov,h.symm,h.sq,quad]

theorem Ortho.mass (h : Ortho P) : Angle.mass P = (P.rank:ℝ) := by
  rw [Angle.mass,h.symm,h.sq,OrthogonalBound.trace _ h.sq]

theorem Ortho.rest (h : Ortho P) : Ortho (1-P) := by
  refine ⟨by simp [h.symm],?_⟩
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,h.sq,sub_self,sub_zero]

theorem Ortho.split (h : Ortho P) (v : Z → ℝ) :
    Moment.test (1-P) v + Moment.test P v = v ⬝ᵥ v := by
  rw [h.rest.test,h.test,quad,quad,sub_mulVec,one_mulVec,dotProduct_sub,sub_add_cancel]

theorem Ortho.one (h : Ortho P) : opLE P 1 := by simpa [opLE,Contractive] using h.short

theorem Ortho.sandwich (h : Ortho P) (M : Matrix Z Z ℝ) (v : Z → ℝ) :
    quad (P*M*P) v = quad M (P *ᵥ v) := by
  rw [quad,quad,← mulVec_mulVec,← mulVec_mulVec,h.inner]

theorem Ortho.push (h : Ortho P) (hm : opLE M a) : opLE (P*M*P) a := by
  intro v
  rw [Moment.test,← mulVec_mulVec,← mulVec_mulVec]
  exact (h.short _).trans ((hm _).trans (mul_le_mul_of_nonneg_left (h.short v) (sq_nonneg _)))

theorem Ortho.tracks {U : Finset X} (h : Ortho P) (hz : Tracks z U n ε) :
    Tracks (send P z) U n ε := by
  intro S hs hn hw D a ha hD
  have hv := hz S hs hn hw _ _ ha (h.push hD)
  have he (i : X) : z i ⬝ᵥ (P*D*P) *ᵥ z i = quad D (P *ᵥ z i) := h.sandwich D _
  simp only [he] at hv
  exact hv

end LogRank.PairBand
