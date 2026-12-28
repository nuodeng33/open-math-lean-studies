module

public import LogRank.NilRepeat

/-! A compact box of measurement arrays contains all contractions. The necessary cube relations are closed. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.NilTest

open Finset
open scoped Classical
variable {Z : Type} {d k s j : ℕ}

open Jet Matrix Square Compression Filter Topology

abbrev Arrays (Z : Type) (d : ℕ) := Key Z d → Key Z d → ℝ

def boxes (Z : Type) (d : ℕ) : Set (Arrays Z d) :=
  {H | ∀ a i, H a i ∈ Set.Icc (-1:ℝ) 1}

theorem boxes_compact (Z : Type) (d : ℕ) : IsCompact (boxes Z d) :=
  isCompact_pi_infinite fun _ => isCompact_pi_infinite fun _ => isCompact_Icc

theorem box_member [Fintype Z] {H : Op Z d} (hh : Moment.Contractive H) :
    (fun a i => H a i) ∈ boxes Z d := by
  intro a i
  have hb := hh (Pi.single i 1)
  rw [Moment.test,mulVec_single_one,dotProduct_single,Pi.single_eq_same,mul_one] at hb
  have he : H a i * H a i ≤ (H.col i) ⬝ᵥ (H.col i) := by
    exact single_le_sum (f := fun a => H a i * H a i)
      (fun l _ => mul_self_nonneg _) (mem_univ a)
  exact abs_le.mp (abs_le_of_sq_le_sq (by rw [sq,one_pow]; exact he.trans hb) zero_le_one)

def conditions (Z : Type) [DecidableEq Z] (d : ℕ) : Set (ℝ × Arrays Z d) :=
  {p | ∀ i, Consistent p.1 (fun a => p.2 a i)}

theorem conditions_closed (Z : Type) [DecidableEq Z] (d : ℕ) : IsClosed (conditions Z d) := by
  have hc (a i : Key Z d) : Continuous (fun p : ℝ × Arrays Z d => p.2 a i) :=
    (continuous_apply_apply a i).comp continuous_snd
  unfold conditions
  rw [Set.ofPred_forall]
  apply isClosed_iInter
  intro i
  simp only [Consistent,central,Set.ofPred_and,Set.ofPred_forall]
  apply IsClosed.inter
  · exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ =>
      isClosed_eq (hc a i) (hc b i)
  exact isClosed_iInter fun a => isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_eq (hc a i) (continuous_fst.mul (hc (shorter a j) i))

end LogRank.NilTest
