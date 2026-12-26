module

public import RankCompetition.TR05.MixedLog

/-!
A single logarithmic mixed block has dimension 2p − 1. After
the pivot and the one-mode rows vanish, the equations on the
two-mode rows reduce to those of the origin jet.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset StructureCompetition.RealProjection
open scoped Classical
namespace RankCompetition.TR05.Group.Mixed

open RankCompetition.TR05.Group.Growth RankCompetition.TR05.Group.Block
variable {d k : ℕ} {n : Fin d → ℕ} {S : Finset (Fin d)}

variable (p : Full n)

def seed (p : Full n) (S : Finset (Fin d)) : Input n S := (1,(liftData p (0,1)).2)

theorem at_seed (w : Core p S) (q : Cell n S) :
    model p (seed p S) w q = w.1.1 + ∑ i ∈ (chart p S).mask q, w.1.2 i +
      ((chart p S).mask q).card * ∑ i ∈ (chart p S).mask q, w.2 i := by
  have he : ell (seed p S).2 q = ((mask p S q).card : ℝ) := by
    have h := sum_mask p q (1 : Coord p S → ℝ)
    rw [show (∑ i ∈ mask p S q, (1 : Coord p S → ℝ) i) =
      ((mask p S q).card : ℝ) from by simp] at h
    exact h.symm
  rw [formula,he]
  simp [seed,prodCell,chart]

theorem seed_injective (hn : ∀ i, 2 ≤ n i) (hd : 3 ≤ S.card) :
    Function.Injective (model p (seed p S)) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro w hw
  let C := chart p S
  have ht (q : Cell n S) : w.1.1 + ∑ i ∈ C.mask q, w.1.2 i +
      (C.mask q).card * ∑ i ∈ C.mask q, w.2 i = 0 :=
    (at_seed p w q).symm.trans (congrFun hw q)
  have ha : w.1.1 = 0 := by simpa [C.empty] using ht C.pivot
  have hu : w.1.2 = -w.2 := by
    funext i
    apply eq_neg_of_add_eq_zero_left
    simpa [ha,C.single] using ht (C.site i)
  have he : jet C (0,0,w.2) = 0 := by
    ext q
    by_cases h : (C.mask q).card = 2
    · have hh := ht q
      rw [h,hu,ha] at hh
      simp only [Pi.neg_apply,sum_neg_distrib,Nat.cast_ofNat] at hh
      simp [jet,h]
      linarith
    simp [jet,h]
  have hv : (0,0,w.2) = (0 : ℝ × (Coord p S → ℝ) × (Coord p S → ℝ)) :=
    jet_injective p hn hd (he.trans (map_zero _).symm)
  have hw' : w.2 = 0 := congrArg (fun u => u.2.2) hv
  exact Prod.ext (Prod.ext ha (by rw [hu,hw',neg_zero];rfl)) hw'

end RankCompetition.TR05.Group.Mixed
