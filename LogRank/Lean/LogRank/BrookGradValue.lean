module

public import LogRank.BrookGradLift

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook.GradProof

open Equiv Finset Matrix Jet Compression
open scoped Classical ComplexConjugate

variable {I J : Type} [Fintype I] {d k m n : ℕ} {F G : FieldOf I}

variable {u v : FieldOf I → ℝ} {a b : ℝ}

theorem Lifted.abs_le (hu : Lifted d k F G u a) (hv : Lifted d k F G v b)
    (hf : Within k F) (hg : Within m G) (hk : k ≤ d)
    (he : ∀ Q : FieldOf I, Within m Q → |u Q| ≤ v Q) : |a| ≤ b := by
  apply _root_.abs_le.mpr
  constructor
  · have h := (hu.scale (-1)).mono hv hf hg hk (fun Q hQ => by
      simpa only [neg_one_mul] using (neg_le_abs (u Q)).trans (he Q hQ))
    rw [neg_one_mul] at h
    exact neg_le.mp h
  exact hu.mono hv hf hg hk (fun Q hQ => (le_abs_self (u Q)).trans (he Q hQ))

theorem Lifted.pair {L M : FieldOf I → FieldOf I} (hl : ConstantOp L) (hm : ConstantOp M)
    (hf : Within k F) (hg : Within m G) (hk : k+m ≤ d) :
    Lifted d k F G (fun Q => bracket d (L Q) (M Q)) (bracket d (F * L G) (F * M G)) := by
  refine ⟨merged d (M G) (L G),expand_product hf (hm.within hg) hf (hl.within hg) hk hk,?_⟩
  intro P T ht
  have hgd := hg.mono (show m ≤ d by omega)
  rw [ht.merged (hm.within hgd) (hl.within hgd),ht.central hl hgd,
    ht.central hm hgd,bracket_symm]

theorem Lifted.square {L : FieldOf I → FieldOf I} (hl : ConstantOp L)
    (hf : Within k F) (hg : Within m G) (hk : k+m ≤ d) :
    Lifted d k F G (fun Q => sqMean d (L Q)) (sqMean d (F * L G)) := by
  simpa only [bracket_self] using Lifted.pair hl hl hf hg hk

theorem Lifted.deriv (b : I → ℝ) (hf : Within k F) (hg : Within m G) (hk : k+m ≤ d) :
    Lifted d k F G (fun Q => load d b Q) (∑ i, b i * sqMean d (F * part i G)) := by
  unfold load
  exact Lifted.sum univ fun i => (Lifted.square (.letter i) hf hg hk).scale (b i)

theorem Lifted.cross {L : I → FieldOf I → FieldOf I} (hl : ∀ i, ConstantOp (L i))
    (hf : Within k F) (hg : Within m G) (hk : k+m ≤ d) :
    Lifted d k F G (fun Q => ∑ i, bracket d (part i Q) (L i Q))
      (∑ i, bracket d (F * part i G) (F * L i G)) :=
  Lifted.sum univ fun i => Lifted.pair (.letter i) (hl i) hf hg hk

end LogRank.Square.Fast.Brook.GradProof
