module

public import LogRank.PairBandSelect

/-! Keep a uniform spectral bound in a neighborhood by discarding at most twice the covariance tolerance. -/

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

structure Local (z : Matrix X Z ℝ) (S : Finset X) (Q : Matrix Z Z ℝ) (a ε : ℝ) : Prop where
  ortho : Ortho Q
  loss : Moment.avg S (fun i => test (1-Q) (z i)) ≤ 2*ε
  flat : limit (Q * StatePick.avg z S * Q) (2*a)

theorem Band.restrict [Nonempty X] (h : Band z a b ε n) (hs : tiny n ≤ prob S) :
    ∃ Q : Matrix Z Z ℝ, Local z S Q a ε := by
  obtain ⟨P,hp,ht,hq⟩ := clip (StatePick.avg_psd z S) (mul_pos (by norm_num : 0 < (2:ℝ)) h.pos)
  have he := h.tracks S (subset_univ _) (PairLaw.nonempty hs) (by rw [card_univ];exact big_iff.mp hs)
    P 1 (by norm_num) hp.one
  refine ⟨1-P,hp.rest,?_,hq⟩
  rw [sub_sub_cancel]
  have hv (i : X) : z i ⬝ᵥ P *ᵥ z i = test P (z i) := (hp.test _).symm
  simp only [hv,mul_one] at he
  rw [← hp.energy] at ht
  linarith only [(abs_le.mp he).2,ht,hp.expected h.flat.upper]

omit [Fintype X] in
theorem Local.ray_bound (h : Local z S Q a ε) (v : Z → ℝ) :
    Moment.avg S (fun i => (v ⬝ᵥ Q *ᵥ z i)^2) ≤ 2*a*(v ⬝ᵥ v) := by
  have hv := h.flat v
  rw [h.ortho.sandwich,ray] at hv
  simpa only [h.ortho.inner] using hv

omit [Fintype X] in
theorem Local.pair (h : Local z S Q a ε) (x y : X) :
    (Q *ᵥ z x) ⬝ᵥ Q *ᵥ z y = z x ⬝ᵥ Q *ᵥ z y := by
  rw [h.ortho.inner (Q *ᵥ z x),mulVec_mulVec,h.ortho.sq,h.ortho.inner]

end LogRank.PairBand
