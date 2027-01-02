module

public import LogRank.HelioTurn

/-! A singular slice may meet the terminal nullspace on the input side. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Helio

open Finset Matrix Jet Compression Square Square.Fast Square.Fast.Brook Square.Fast.Sobolev
open scoped Classical
variable {Z I J X : Type} [Fintype Z] [Fintype I] [Fintype J]
    {d n N i j l : ℕ} {u v : Coef Z d} {a b c : ℝ}

open PairBand Arc
variable {V : Matrix I J ℝ} {M : Matrix I (I × I) ℝ}

def mask (S : Finset I) : Matrix I I ℝ := diagonal (PairLaw.ind S)

omit [Fintype I] in
theorem mask_symm (S : Finset I) : (mask S)ᵀ = mask S :=
  diagonal_transpose _

theorem axis_short (V : Matrix I J ℝ) : Moment.Contractive (Sharp.axis V).O :=
  columns_shorten _ (Sharp.axis V).right

theorem axis_mask (V : Matrix I J ℝ) (S : Finset I) :
    (Sharp.axis V).O * mask S = Spectrum.blockOf (Sharp.axis V) S * (Sharp.axis V).O := by
  rw [Spectrum.blockOf,BinaryGrowth.rebuild,Matrix.mul_assoc _ (Sharp.axis V).Oᵀ,
    (Sharp.axis V).right,Matrix.mul_one]
  rfl

theorem axis_input (V : Matrix I J ℝ) (S : Finset I) (ha : 0 ≤ a)
    (hs : ∀ k ∈ S, (Sharp.axis V).d k ≤ a) :
    Cost (((Sharp.axis V).O * mask S)ᵀ * V) a := by
  have hc : Cost (Spectrum.blockOf (Sharp.axis V) S * V)ᵀ a := by
    apply Sharp.of_limit
    rw [transpose_transpose,transpose_mul,(Spectrum.proj _ _).symm,
      Matrix.mul_assoc,← Matrix.mul_assoc V,← Matrix.mul_assoc]
    exact Spectrum.low (Sharp.axis V) S ha hs
  have hg : Cost (Spectrum.blockOf (Sharp.axis V) S * V) a := by
    simpa only [transpose_transpose] using hc.transp ha
  rw [axis_mask,transpose_mul,(Spectrum.proj _ _).symm,Matrix.mul_assoc]
  simpa only [one_mul] using (cost_one (axis_short V).trans).comp hg zero_le_one

theorem axis_output (V : Matrix I J ℝ) (S : Finset I) (hb : 0 < b)
    (hs : ∀ k ∈ S, b ≤ (Sharp.axis V).d k) :
    ∃ C, V*C = (Sharp.axis V).O * mask S ∧ Cost C b⁻¹ := by
  obtain ⟨C,hc,he⟩ := Sharp.inverse V hb
  have hs' : Sharp.cut V b * Spectrum.blockOf (Sharp.axis V) S =
      Spectrum.blockOf (Sharp.axis V) S := by
    rw [Sharp.cut,Spectrum.blockOf,Spectrum.blockOf,Angle.build_prod (Sharp.axis V).right]
    congr 1
    funext k
    by_cases hk : k ∈ S
    · have hu : k ∈ Sharp.keep V b := mem_filter.mpr ⟨mem_univ _,hs k hk⟩
      simp [PairLaw.ind,hk,hu]
    simp [PairLaw.ind,hk]
  refine ⟨C * ((Sharp.axis V).O * mask S),?_,?_⟩
  · rw [← Matrix.mul_assoc,hc,axis_mask,← Matrix.mul_assoc,hs']
  rw [axis_mask]
  have hl := (cost_one (Spectrum.proj (Sharp.axis V) S).short).comp
    (cost_one (axis_short V)) zero_le_one
  simpa only [mul_one] using he.comp hl (inv_pos.mpr hb).le

theorem Rotation.axes [DecidableEq I] (h : Rotation V M) (S T : Finset I)
    (ha : 0 ≤ a) (hb : 0 < b)
    (hs : ∀ k ∈ S, (Sharp.axis V).d k ≤ a)
    (ht : ∀ k ∈ T, b ≤ (Sharp.axis V).d k) :
    let O := (Sharp.axis V).O
    Cost (Exchange.turn (mask T * (Oᵀ * M * kronecker O O) *
      kronecker (mask S) (1 : Matrix I I ℝ))) (8*a*b⁻¹) := by
  intro O
  have he : mask T * (Oᵀ * M * kronecker O O) * kronecker (mask S) (1 : Matrix I I ℝ) =
      (O * mask T)ᵀ * M * kronecker (O * mask S) O := by
    simp only [transpose_mul,mask_symm,Matrix.mul_assoc,
      Matrix.kronecker,← Matrix.mul_kronecker_mul,Matrix.mul_one]
  obtain ⟨C,hC,hc⟩ := axis_output V T hb ht
  rw [he]
  exact h.turn hC (axis_input V S ha hs) hc (axis_short V) ha

end LogRank.Helio
