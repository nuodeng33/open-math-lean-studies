import DescentStep
namespace MF01.General
open Polynomial
noncomputable section

/-- Output-only deterministic repeated square-root descent from degree 2^m
to degree 2^j. The proof never assumes a particular input lift. -/
def recoverAt : ℕ → P → ℕ → P
  | 0,F,_ => F
  | m+1,F,j => if m+1≤j then F else recoverAt m (squareRootRec F (2^m)) j

theorem recoverAt_top (m:ℕ) (F:P) : recoverAt m F m=F := by cases m <;> simp [recoverAt]

def topPlus (u d:ℕ→ℕ→ℝ) (j:ℕ) (F:P) : Prop :=
  F-canonicalFlag u d j∈canonicalSpace u d (j-1)

theorem topPlus_step (u d:ℕ→ℕ→ℝ) (m:ℕ) (hm:3≤m) (F:P)
    (h:topPlus u d m F) :
    topPlus u d (m-1) (squareRootRec F (2^(m-1))) ∧
    (F-(squareRootRec F (2^(m-1)))^2).natDegree<2^(m-1) ∧
    F-(squareRootRec F (2^(m-1)))^2 + gateD u d (m-3)^2 ∈ canonicalSpace u d (m-1) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hm
  -- m = 3+j
  rw [add_comm] at h
  change F-canonicalFlag u d (j+3)∈canonicalSpace u d (j+2) at h
  have he : F=canonicalFlag u d (j+3)+(F-canonicalFlag u d (j+3)) := by ring
  have H := canonical_descent_step u d j F _ he h
  simpa [topPlus,add_comm 3 j] using H

theorem recovered_topPlus (u d:ℕ→ℕ→ℝ) (m:ℕ) (F:P) (h:topPlus u d m F)
    (j:ℕ) (hj:2≤j) (hjm:j≤m) : topPlus u d j (recoverAt m F j) := by
  induction m generalizing F with
  | zero => omega
  | succ m ih =>
    by_cases he : j=m+1
    · subst j
      simpa only [recoverAt_top] using h
    · have hm : 3≤m+1 := by omega
      have H := (topPlus_step u d (m+1) hm F h).1
      simp only [Nat.add_sub_cancel] at H
      rw [recoverAt]
      simp only [show ¬m+1≤j by omega,ite_false]
      exact ih _ H (by omega)

theorem recoverAt_adjacent (m j:ℕ) (hj:1≤j) (hjm:j≤m) (F:P) :
    recoverAt m F (j-1)=squareRootRec (recoverAt m F j) (2^(j-1)) := by
  induction m generalizing F with
  | zero => omega
  | succ m ih =>
    by_cases he:j=m+1
    · subst j
      rw [recoverAt_top]
      simp only [Nat.add_sub_cancel,recoverAt,show ¬m+1≤m by omega,ite_false]
      rw [recoverAt_top]
    · have hlt : ¬m+1≤j := by omega
      rw [recoverAt,recoverAt]
      simp only [hlt,show ¬m+1≤j-1 by omega,ite_false]
      exact ih (by omega) _

theorem recovered_remainder (u d:ℕ→ℕ→ℝ) (m:ℕ) (F:P) (h:topPlus u d m F)
    (j:ℕ) (hj:3≤j) (hjm:j≤m) :
    (recoverAt m F j-(recoverAt m F (j-1))^2).natDegree<2^(j-1) ∧
    recoverAt m F j-(recoverAt m F (j-1))^2+gateD u d (j-3)^2∈canonicalSpace u d (j-1) := by
  have htop := recovered_topPlus u d m F h j (by omega) hjm
  rw [recoverAt_adjacent m j (by omega) hjm]
  exact (topPlus_step u d j hj _ htop).2

variable {P₀ : Type*} [NormedAddCommGroup P₀] [NormedSpace ℝ P₀]

theorem recoverAt_smooth {F:P₀→P} (hF:CoeffSmooth F) (m j:ℕ) :
    CoeffSmooth (fun p=>recoverAt m (F p) j) := by
  induction m generalizing F with
  | zero => exact hF
  | succ m ih =>
    rw [show (fun p=>recoverAt (m+1) (F p) j) =
      (fun p=>if m+1≤j then F p else recoverAt m (squareRootRec (F p) (2^m)) j) from rfl]
    by_cases h:m+1≤j
    · simpa [h] using hF
    · simp only [h,ite_false]
      exact ih (squareRootRec_smooth hF _)

#print axioms recovered_topPlus
#print axioms recovered_remainder
#print axioms recoverAt_smooth
end
end MF01.General
