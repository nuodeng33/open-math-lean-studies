import MAISO4Trial
import MAISO4Drop

/-! # Exact orthogonal padding, from four features to all m = n+1 -/
open MeasureTheory Set
open scoped BigOperators Classical Topology
namespace MAIS.O4.Rank
noncomputable section

open SparseUniform O4FirstCap
variable {n m : ℕ} {S c : ℝ}



def extend (W : Net n m) : Net (n+1) (m+1) :=
  Fin.cons (Fin.cons 1 0) fun r => Fin.cons 0 (W r)

theorem pad_loss (W : Net n m) (b : X m) (hS : 0 ≤ S) (hu : S < 1) :
    tiedRisk S (extend W) (Fin.cons 0 b) = tiedRisk S W b := by
  have hi : row S (extend W) (Fin.cons 0 b) 0 = 0 := by
    refine (row_zero_iff hS hu _ _ _).mpr ⟨by simp,fun j => ?_⟩
    refine Fin.cases ?_ (fun i => ?_) j
    · simp [Matrix.mul_apply,Fin.sum_univ_succ,extend]
    · simp [Matrix.mul_apply,Fin.sum_univ_succ,extend]
  rw [omit_loss hS hu 0 hi]
  have hg (i j : Fin m) :
      ((omitCol (extend W) 0).transpose * omitCol (extend W) 0) i j = (W.transpose * W) i j := by
    simp [Matrix.mul_apply, omitCol,extend,Fin.sum_univ_succ]
  have hb : (Fin.cons (α := fun _ : Fin (m+1) => ℝ) 0 b ∘ (0:Fin (m+1)).succAbove) = b :=
    by ext; simp
  simp only [hb,tiedRisk,hg]

theorem trial_padded (n : ℕ) (hn : 3 ≤ n) (hS : 0 ≤ S) (hu : S < 1) :
    ∃ W : Net n (n+1), ∃ b : X (n+1), tiedRisk S W b ≤ 1073/12960 + 4*S := by
  induction n,hn using Nat.le_induction with
  | base =>
    obtain ⟨W,_,_,h⟩ := trial_network
    exact ⟨W,fun _ => 1/2,h S hS hu.le⟩
  | succ n hn ih =>
    obtain ⟨W,b,h⟩ := ih
    exact ⟨extend W,Fin.cons 0 b,(pad_loss W b hS hu).trans_le h⟩

theorem trial_bound_all (hn : 3 ≤ n) (hm : m = n+1) (hS : 0 ≤ S) (hu : S < 1) :
    frontier m n S 1 ≤ 1073/12960 + 4*S := by
  subst m
  obtain ⟨W,b,h⟩ := trial_padded n hn hS hu
  exact (cap_lower (unrestricted W) b).trans h

#print axioms trial_bound_all

end
end MAIS.O4.Rank
