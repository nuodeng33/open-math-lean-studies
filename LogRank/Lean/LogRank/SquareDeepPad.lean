module

public import LogRank.SquareSlotFit
public import LogRank.SquareAdvGrade
public import LogRank.JetDamp

/-! Restriction and zero extension in the physical length, and the compression of a sensor. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square

open Equiv Finset Matrix
open Jet Compression
open scoped Classical

variable {Z X : Type} {j d : ℕ}

def keyPad (Z : Type) (h : j ≤ d) : Matrix (Key Z d) (Key Z j) ℝ :=
  Matrix.of fun a b => if a = embed Z h b then 1 else 0

variable [Fintype Z]

theorem keyPad_left {I : Type} (h : j ≤ d) (M : Matrix (Key Z d) I ℝ)
    (a : Key Z j) (i : I) : ((keyPad Z h)ᵀ * M) a i = M (embed Z h a) i := by
  simp [Matrix.mul_apply,keyPad]

theorem keyPad_right {I : Type} (h : j ≤ d) (M : Matrix I (Key Z d) ℝ)
    (i : I) (b : Key Z j) : (M * keyPad Z h) i b = M i (embed Z h b) := by
  simp [Matrix.mul_apply,keyPad]

theorem keyPad_norm (h : j ≤ d) : (keyPad Z h)ᵀ * keyPad Z h = 1 := by
  ext i l
  rw [keyPad_left]
  simp [keyPad,Matrix.one_apply]

theorem keyPad_short (Z : Type) [Fintype Z] (h : j ≤ d) :
    Moment.Contractive (keyPad Z h) := by
  intro u
  change (keyPad Z h *ᵥ u) ⬝ᵥ (keyPad Z h *ᵥ u) ≤ u ⬝ᵥ u
  rw [adjoint, mulVec_mulVec, keyPad_norm, one_mulVec]

theorem deep_comp {I L T : Type} [Fintype I] [Fintype L] [Fintype T]
    {M : Matrix I L ℝ} {N : Matrix L T ℝ} (hm : Moment.Contractive M)
    (hn : Moment.Contractive N) : Moment.Contractive (M * N) := by
  intro u
  rw [Moment.test, ← mulVec_mulVec]
  exact (hm _).trans (hn _)

def squeeze (h : j ≤ d) (P : Op Z d) : Op Z j :=
  (keyPad Z h)ᵀ * P * keyPad Z h

theorem squeeze_short (h : j ≤ d) {P : Op Z d} (hp : Moment.Contractive P) :
    Moment.Contractive (squeeze h P) :=
  deep_comp (deep_comp (keyPad_short Z h).trans hp) (keyPad_short Z h)

def expandProbe (h : j ≤ d) (P : Op Z d) (H : Op Z j) : Op Z d :=
  P * keyPad Z h * H * (keyPad Z h)ᵀ

theorem expandProbe_short (h : j ≤ d) {P : Op Z d} {H : Op Z j}
    (hp : Moment.Contractive P) (hh : Moment.Contractive H) :
    Moment.Contractive (expandProbe h P H) :=
  deep_comp (deep_comp (deep_comp hp (keyPad_short Z h)) hh) (keyPad_short Z h).trans

theorem expandProbe_mass (h : j ≤ d) {P : Op Z d} (hp : Moment.Contractive P)
    (H : Op Z j) : Angle.mass (expandProbe h P H) ≤ Angle.mass H := by
  have hu := (cost_one (deep_comp hp (keyPad_short Z h))).frobenius H
  have hv := (cost_one (keyPad_short Z h).trans).right_mul zero_le_one (P * keyPad Z h * H)
  rw [one_mul] at hu hv
  exact hv.trans hu

theorem expandProbe_pos (h : j ≤ d) (z : X → Z → ℝ) (x : X) (H : Op Z j)
    (a : Key Z d) : (expandProbe h (F z x) H).col a ∈ positive z x := by
  apply F_identity
  unfold expandProbe
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, F_idem]

theorem expandProbe_low (h : j ≤ d) (P : Op Z d) (H : Op Z j) (i : Key Z j) :
    truncate h ((expandProbe h P H).col (embed Z h i)) = (squeeze h P * H).col i := by
  funext a
  have he : (keyPad Z h)ᵀ * expandProbe h P H * keyPad Z h = squeeze h P * H := by
    unfold expandProbe squeeze
    simp only [Matrix.mul_assoc,keyPad_norm,Matrix.mul_one]
  change expandProbe h P H (embed Z h a) (embed Z h i) = _
  rw [← he]
  exact (keyPad_left h _ a (embed Z h i)).symm.trans
    (keyPad_right h _ a i).symm

end LogRank.Square
