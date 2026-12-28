module

public import LogRank.LiftPull

/-! Closed constraints and continuous readings for the lowered rectangular matrix. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.NilTest

open Finset
open scoped Classical
variable {Z : Type} {d k s j : ℕ}

open Jet Matrix Square Compression Filter Topology
variable {I : Type} {b t : ℕ} {τ ρ ε a L R : ℝ}

def admissible (I : Type) [DecidableEq I] (b : ℕ) (hd : 1 ≤ d) (ρ : ℝ) :
    Set (ℝ × Arrays (Key I b) d) :=
  {p | ∀ i, Consistent p.1 (lowerMoments hd ρ ((Matrix.of p.2).col i))}

theorem lower_cont (hd : 1 ≤ d) (ρ : ℝ) (i : Key (Key I b) d) :
    Continuous (fun p : ℝ × Arrays (Key I b) d =>
      lowerMoments hd ρ ((Matrix.of p.2).col i)) := by
  apply continuous_pi
  intro w
  change Continuous (fun p : ℝ × Arrays (Key I b) d =>
    if w.val.length = 0 then p.2 (empty _ _) i else ρ⁻¹ * p.2 ⟨[w],hd⟩ i)
  by_cases hw : w.val.length = 0
  · simp only [hw,ite_true]
    exact (continuous_apply_apply _ i).comp continuous_snd
  simp only [hw,ite_false]
  exact continuous_const.mul ((continuous_apply_apply _ i).comp continuous_snd)

theorem admissible_closed (I : Type) [DecidableEq I] (b : ℕ) (hd : 1 ≤ d) (ρ : ℝ) :
    IsClosed (admissible I b hd ρ) := by
  have hc (a : Key I b) (i : Key (Key I b) d) :
      Continuous (fun p : ℝ × Arrays (Key I b) d =>
        lowerMoments hd ρ ((Matrix.of p.2).col i) a) :=
    (continuous_apply a).comp (lower_cont hd ρ i)
  unfold admissible
  rw [Set.ofPred_forall]
  apply isClosed_iInter
  intro i
  simp only [Consistent,central,Set.ofPred_and,Set.ofPred_forall]
  apply IsClosed.inter
  · exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ =>
      isClosed_eq (hc a i) (hc b i)
  exact isClosed_iInter fun a => isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_eq (hc a i) (continuous_fst.mul (hc (shorter a j) i))

variable [Fintype I]

def lowered (hd : 1 ≤ d) (ρ : ℝ) (H : Arrays (Key I b) d) :
    Matrix (Key I b) (Key (Key I b) d) ℝ :=
  Matrix.of (fun w i => lowerMoments hd ρ ((Matrix.of H).col i) w)

theorem lowered_cont (hd : 1 ≤ d) (ρ : ℝ)
    {q : ℝ → Key I b → ℝ} (hq : Continuous q) (t : ℕ) :
    Continuous (fun p : ℝ × Arrays (Key I b) d =>
      en (Square.read (lowered hd ρ p.2) (q p.1) t)) := by
  apply cont_en
  apply continuous_pi
  intro y
  exact (hq.comp continuous_fst).dotProduct
    (cont_chain (fun i (p : ℝ × Arrays (Key I b) d) => lowerMoments hd ρ ((Matrix.of p.2).col (y i)))
      (fun i => lower_cont hd ρ (y i)))

end LogRank.NilTest
