module

public import LogRank.NilCompact

/-! Polynomial dependence of the entire measurement on the coefficients and on the probe. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.NilTest

open Finset
open scoped Classical
variable {Z : Type} {d k s j : ℕ}

open Jet Matrix Square Compression Filter Topology

variable [Fintype Z] {U : Type} [TopologicalSpace U]

theorem cont_mix {f g : U → Key Z d → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => mix (f x) (g x)) := by
  have ht : Continuous (fun x => Moment.tens (f x) (g x)) :=
    continuous_pi fun p => ((continuous_apply p.1).comp hf).mul ((continuous_apply p.2).comp hg)
  exact (continuous_const (y := (cut Z d)ᵀ)).matrix_mulVec ht

theorem cont_chain (u : Fin s → U → Key Z d → ℝ) (h : ∀ i, Continuous (u i)) :
    Continuous (fun x => mixChain (fun i => u i x)) := by
  induction s with
  | zero => simp only [mixChain]; exact continuous_const
  | succ s ih =>
    exact cont_mix (h 0) (ih (fun i => u i.succ) (fun i => h i.succ))

theorem cont_en {I : Type} [Fintype I] {v : U → I → ℝ} (hv : Continuous v) :
    Continuous (fun x => en (v x)) := hv.dotProduct hv

theorem cont_all_read {q : ℝ → Key Z d → ℝ} (hq : Continuous q) (s : ℕ) :
    Continuous (fun p : ℝ × Arrays Z d => en (Square.read (Matrix.of p.2) (q p.1) s)) := by
  apply cont_en
  apply continuous_pi
  intro y
  have hu (i : Fin s) : Continuous (fun p : ℝ × Arrays Z d => (Matrix.of p.2).col (y i)) :=
    continuous_pi fun a => (continuous_apply_apply a (y i)).comp continuous_snd
  exact (hq.comp continuous_fst).dotProduct (cont_chain _ hu)

end LogRank.NilTest
