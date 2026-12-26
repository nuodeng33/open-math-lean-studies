import RecursiveFlagPivot
namespace MF01.General
open Polynomial Set
noncomputable section

def lowerPart (u d : ℕ→ℕ→ℝ) (k:ℕ) (c : ℕ→ℝ) : P :=
  ∑ i ∈ Finset.Icc 2 (k-1),C (c i)*canonicalFlag u d i

theorem lowerPart_degree (u d : ℕ→ℕ→ℝ) (k:ℕ) (hk:2≤k) (c:ℕ→ℝ) :
    (lowerPart u d k c).natDegree≤2^k/2 := by
  have hpow : (2:ℕ)^k/2 = 2^(k-1) := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
    simp [pow_succ]
  rw [hpow]
  unfold lowerPart
  apply natDegree_sum_le_of_forall_le
  intro i hi
  have hi' : i≤k-1 := (Finset.mem_Icc.mp hi).2
  apply natDegree_mul_le.trans
  rw [(canonicalFlag_degree_monic u d i).1]
  simpa using Nat.pow_le_pow_right (by decide : 2>0) hi'

variable {P₀ : Type*} [NormedAddCommGroup P₀] [NormedSpace ℝ P₀] [FiniteDimensional ℝ P₀]

omit [FiniteDimensional ℝ P₀] in
theorem lowerPart_smooth (u d : P₀→ℕ→ℕ→ℝ) (k:ℕ) (c:P₀→ℕ→ℝ)
    (hu:∀ j i,ContDiff ℝ 1 (fun p=>u p j i)) (hd:∀ j i,ContDiff ℝ 1 (fun p=>d p j i))
    (hc:∀ j,ContDiff ℝ 1 (fun p=>c p j)) :
    CoeffSmooth (fun p=>lowerPart (u p) (d p) k (c p)) := by
  unfold lowerPart
  exact coeffSmooth_sum _ (fun i _ => coeffSmooth_mul (coeffSmooth_C (hc i)) (canonicalFlag_smooth u d hu hd i))

def recursiveDependence (u d:P₀→ℕ→ℕ→ℝ) (c1 c2:P₀→ℕ→ℝ) (k:ℕ) : Set (P₀ × R3 × R3) :=
  trueDependence (fun p=>canonicalFlag (u p) (d p))
    (fun p=>lowerPart (u p) (d p) k (c1 p))
    (fun p=>lowerPart (u p) (d p) k (c2 p)) k

/-- Actual canonical (3) flags generated from arbitrary free coefficient
functions. No hypotheses about rank, zero strata or flag degree remain. -/
theorem recursive_dependence_cover (u d:P₀→ℕ→ℕ→ℝ) (c1 c2:P₀→ℕ→ℝ) (k:ℕ) (hk:2≤k)
    (hu:∀ j i,ContDiff ℝ 1 (fun p=>u p j i)) (hd:∀ j i,ContDiff ℝ 1 (fun p=>d p j i))
    (hc1:∀ j,ContDiff ℝ 1 (fun p=>c1 p j)) (hc2:∀ j,ContDiff ℝ 1 (fun p=>c2 p j)) :
    HasThinCover (Dom4 P₀) (recursiveDependence u d c1 c2 k) := by
  apply true_dependence_cover _ _ _ k hk
  · intro p j _
    exact (canonicalFlag_degree_monic (u p) (d p) j).1
  · intro p
    exact (canonicalFlag_degree_monic (u p) (d p) k).2
  · intro p; rw [canonicalFlag]
  · intro p; rw [canonicalFlag]
  · exact fun p => lowerPart_degree (u p) (d p) k hk (c1 p)
  · exact fun p => lowerPart_degree (u p) (d p) k hk (c2 p)
  · exact canonicalFlag_smooth u d hu hd
  · exact lowerPart_smooth u d k c1 hu hd hc1
  · exact lowerPart_smooth u d k c2 hu hd hc2

omit [FiniteDimensional ℝ P₀] in
theorem recursive_dependence_closed (u d:P₀→ℕ→ℕ→ℝ) (c1 c2:P₀→ℕ→ℝ) (k:ℕ) (hk:2≤k)
    (hu:∀ j i,ContDiff ℝ 1 (fun p=>u p j i)) (hd:∀ j i,ContDiff ℝ 1 (fun p=>d p j i))
    (hc1:∀ j,ContDiff ℝ 1 (fun p=>c1 p j)) (hc2:∀ j,ContDiff ℝ 1 (fun p=>c2 p j)) :
    IsClosed (recursiveDependence u d c1 c2 k) := by
  apply true_dependence_closed _ _ _ k hk
  · intro p j _; exact (canonicalFlag_degree_monic (u p) (d p) j).1
  · intro p; exact (canonicalFlag_degree_monic (u p) (d p) k).2
  · intro p; rw [canonicalFlag]
  · intro p; rw [canonicalFlag]
  · exact canonicalFlag_smooth u d hu hd
  · exact lowerPart_smooth u d k c1 hu hd hc1
  · exact lowerPart_smooth u d k c2 hu hd hc2

#print axioms recursive_dependence_cover
#print axioms recursive_dependence_closed
end
end MF01.General
