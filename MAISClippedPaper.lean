module

public import MAISProjection
public import MAISMultiJump
public import MAISFullRank
public import MAISHighSparsity
public import MAISRecoveryComparison

@[expose] public section

/-! Single import for the nine numbered results of the 10 December 2026 manuscript.
Theorem 2 regroups the existing population-frontier results of the pinned archive. -/
open Set
namespace MAIS.AlignmentFrontier.Tied.Paper
noncomputable section

theorem theorem2 {m k : ℕ} {s : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hk : 0 < k) (hkm : k < m) :
    frontier m k s 0 = ((m - k : ℕ) : ℝ) * variance s ∧
    impurityThreshold m k s = 0 ∧
    (∀ δ : ℝ, 0 < δ → frontier m k s δ < frontier m k s 0) ∧
    ∀ e ∈ Ioo (0 : ℝ) 1, frontier m k s (e^2/(1+e^2)) ≤
      ((m-k:ℕ):ℝ)*variance s - s^2*((1-s)/2)^2*e^2*(1-e)^2/(1+e^2)^2 :=
  ⟨frontier_zero hs.le hs'.le hk hkm, o48_part1 hs hs' hk hkm,
    fun _ h => frontier_strict hs hs' hk hkm h,
    fun _ h => frontier_tilt_exact_budget hs.le hs'.le hk hkm h.1.le h.2.le⟩

#check Projection.lemma1
#print axioms Projection.lemma1
#check theorem2
#print axioms theorem2
#check Jump.theorem3_one
#print axioms Jump.theorem3_one
#check Jump.theorem3_many
#print axioms Jump.theorem3_many
#check FullRank.proposition4
#print axioms FullRank.proposition4
#check theorem5
#print axioms theorem5
#check proposition6
#print axioms proposition6
#check Pair.lemma7
#print axioms Pair.lemma7
#check Pair.theorem8
#print axioms Pair.theorem8
#check Recovery.proposition9
#print axioms Recovery.proposition9

end
end MAIS.AlignmentFrontier.Tied.Paper
