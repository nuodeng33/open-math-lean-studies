module

public import StructureCompetition.SignedGluing.Tolerance

/-!
# A compact box for restoring products after transport

SIGNED-GLUING.md §2. Only the visible square, the old and cross
coordinates and the signed scalar perturbation are kept in this box.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

abbrev Stored := ℝ × Coords × Six

def storage (A : Set TrialSpace) (K : ℝ) : Set Input :=
  A ×ˢ Metric.closedBall (0 : Stored) (K+magnitude K)

def Restores (A : Set TrialSpace) (K L : ℝ) :=
  1 ≤ L ∧ ∀ x ∈ storage A K, ∀ y ∈ storage A K,
    dist (restorePoint x) (restorePoint y) ≤ L*dist x y

variable {A : Set TrialSpace} {K L : ℝ} {x y : TrialSpace} {v : Coords} {r s : Six} {t : ℝ}

theorem Controlled.restores (h : Controlled A K) (hc : IsCompact A) :
    ∃ L, Restores A K L :=
  uniform_lipschitz (hc.prod (isCompact_closedBall (0:Stored) (K+magnitude K)))
    (fun _ hx => restore_smooth (h.regular _ hx.1))

theorem stored_norm (hv : ‖v‖ ≤ K) (hr : ‖r‖ ≤ K) : ‖((0,v,r) : Stored)‖ ≤ K := by
  rw [Prod.norm_def,Prod.norm_def,norm_zero]
  exact max_le ((norm_nonneg _).trans hv) (max_le hv hr)

theorem stored_change {d : ℝ} (ht : |t| ≤ d) (hr : dist r s ≤ d) :
    dist ((0,v,r) : Stored) (t,v,s) ≤ d := by
  rw [Prod.dist_eq,Prod.dist_eq,dist_self,dist_zero_left,Real.norm_eq_abs]
  exact max_le ht (max_le (dist_nonneg.trans hr) hr)

theorem Restores.bound (h : Restores A K L)
    (hx : x ∈ A) (hy : y ∈ A) (hv : ‖v‖ ≤ K) (hr : ‖r‖ ≤ K)
    {d : ℝ} (hd : dist x y ≤ d) (ht : |t| ≤ d) (hs : dist r s ≤ d)
    (hm : d ≤ magnitude K) :
    dist (restorePoint (x,0,v,r)) (restorePoint (y,t,v,s)) ≤ L*d := by
  have hh := stored_change (v:=v) ht hs
  have hb := stored_norm hv hr
  have h₁ : (x,0,v,r) ∈ storage A K := by
    refine ⟨hx,?_⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    exact hb.trans (le_add_of_nonneg_right ((dist_nonneg.trans hd).trans hm))
  have h₂ : (y,t,v,s) ∈ storage A K := by
    refine ⟨hy,?_⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    have h₃ := dist_triangle ((t,v,s):Stored) (0,v,r) 0
    rw [dist_zero_right,dist_zero_right,dist_comm] at h₃
    exact h₃.trans ((add_le_add (hh.trans hm) hb).trans_eq (add_comm ..))
  apply (h.2 _ h₁ _ h₂).trans
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans h.1)
  rw [Prod.dist_eq]
  exact max_le hd hh

end
end StructureCompetition.SignedGluing
