module

public import LogRank.PairBandData

/-! Simultaneously obtain a flat band, the reconstruction operator, and stability inherited from the unprojected observations. -/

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
variable [Fintype X] {S : Finset X}

theorem retain [Nonempty X] (hr : z.rank ≤ 2^k) (hu : ∀ i, z i ⬝ᵥ z i = 1)
    (ht : Tracks z univ n ε) :
    ∃ (a : ℝ) (u D : Matrix X Z ℝ), tiny k ≤ a ∧ a ≤ 1 ∧
      Band u a (1/(2*(k+1:ℝ))) ε n ∧ Recovers z u D a := by
  let V := StatePick.view z univ
  have he : (StatePick.avg z univ).trace = 1 := by
    rw [kernel,covariance_trace]
    exact (avg_congr fun i _ => hu i).trans (avg_const univ_nonempty _)
  obtain ⟨j,hj,hg⟩ := Spectrum.middle V he ((StatePick.avg_rank z _).trans hr)
  let A := Spectrum.window V j
  let P := Spectrum.blockOf V A
  have hp : Ortho P := Spectrum.proj V _
  have h₀ := tiny_pos j
  obtain ⟨B,hb,hc,hd⟩ := Spectrum.recover V j
  have hl : limit (P*StatePick.avg z univ*P) (tiny j) :=
    Spectrum.low V A h₀.le fun i hi => (mem_filter.mp (mem_sdiff.mp hi).1).2
  refine ⟨tiny j,send P z,send B z,tiny_rev hj,tiny_le j,
    ⟨h₀,fun i => (hp.short _).trans_eq (hu i),?_,flat_of hp.symm hl,hp.tracks ht⟩,
    inverse hb hc hd⟩
  change _ ≤ Moment.avg univ (fun i => test P (z i))
  rw [hp.energy,Spectrum.part]
  exact hg

theorem Flat.upper (h : Flat z a) : limit (StatePick.avg z univ) a := by
  intro v
  rw [ray]
  exact h v

theorem Flat.applied (h : Flat z a) (D : Matrix Z Z ℝ) :
    mean (fun i => test D (z i)) ≤ a * mass D := by
  have hu : mean (fun i => test D (z i)) = ∑ j, mean (fun i => (D j ⬝ᵥ z i)^2) := by
    rw [← sum_out]
    simp only [Moment.test,mulVec,dotProduct,pow_two]
  rw [hu,mass_sum,Finset.mul_sum]
  exact sum_le_sum fun i _ => by simpa only [dotProduct,pow_two] using h (D i)

theorem Flat.product (h : Flat z a) (ha : 0 ≤ a) (hu : UnitRows z) [Nonempty X] :
    mean (fun i => mean (fun j => (z i ⬝ᵥ z j)^2)) ≤ a := by
  apply PairLaw.cap
  intro i
  apply (h _).trans
  exact mul_le_of_le_one_right ha (hu i)

end LogRank.PairBand
