import PoolSubspace
import LiftWeights

open Matrix Module MeasureTheory Set Finset
namespace TestCost
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {Q : Matrix ι ι ℤ}

def rational_pool (Q : Matrix ι ι ℤ) :=
  ∃ (κ : Type) (_ : Fintype κ) (z : κ → ι → ℤ) (p : κ → ℚ),
    (∀ k, z k ≠ 0) ∧ (∀ k, 0 ≤ p k) ∧ (∑ k, p k = 1) ∧
    (∀ i j, ∑ k, p k * ((z k i : ℚ) * z k j) = (Q i j : ℚ)) ∧
    ∀ x, toR Q *ᵥ x = 0 → ∀ k, castVec (z k) ⬝ᵥ x = 0

theorem exact_pool (hp : (toR Q).PosSemidef) (hn : Q ≠ 0) :
    rational_pool Q := by
  have hh := same_support hp hn
  obtain ⟨K,fin,a,g,ha,ha',hg,h⟩ := mem_convexHull_iff_exists_fintype.mp hh
  have hm (k : K) : ∃ z : ι → ℤ, z ≠ 0 ∧
      (∀ x, toR Q *ᵥ x = 0 → castVec z ⬝ᵥ x = 0) ∧ toR (outer z) = g k := hg k
  choose z hnz hz he using hm
  let M : K → ι × ι → ℚ := fun k ij => (z k ij.1 : ℚ) * z k ij.2
  let b : ι × ι → ℚ := fun ij => (Q ij.1 ij.2 : ℚ)
  have hd (l : ι × ι) : (∑ k, a k * (M k l : ℝ)) = (b l : ℝ) := by
    have hh := congrArg (fun U : Matrix ι ι ℝ => U l.1 l.2) h
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul] at hh
    simp only [M,b,Rat.cast_mul,Rat.cast_intCast]
    change ∑ k, _ = toR Q l.1 l.2
    rw [←hh]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [←he,converted,vecMulVec_apply]
    rfl
  obtain ⟨p,hp1,hp2,hp3⟩ := SharedLift.descendWeights Finset.univ M b a
    (fun i _ => ha i) ha' hd
  exact ⟨K,fin,z,p,hnz,fun k => (hp1 k (mem_univ _)).1,hp2,
      fun i j => hp3 (i,j),fun x hx k => hz k x hx⟩

end
end TestCost
