import HalfFeed
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

noncomputable section
open Finset StructureCompetition Module LogRank LogRank.RealMenu
namespace HalfTest

variable {ι X : Type} [Fintype ι] [DecidableEq ι]

def realA (i j k l : ι) : (ι → ℝ) →ₗ[ℝ] ℝ where
  toFun x := 2*x i + x j - x k - 2*x l
  map_add' _ _ := by simp; ring
  map_smul' _ _ := by simp; ring

def realB (i j k l : ι) : (ι → ℝ) →ₗ[ℝ] ℝ where
  toFun x := x i - 2*x j + 2*x k - x l
  map_add' _ _ := by simp; ring
  map_smul' _ _ := by simp; ring

omit [Fintype ι] [DecidableEq ι] in
theorem convertA (i j k l : ι) (z : V ι) :
    realA i j k l (fun e => (z e).re) = (A i j k l z).re := by
  simp [realA,A,Complex.mul_re]

omit [Fintype ι] [DecidableEq ι] in
theorem convertB (i j k l : ι) (z : V ι) :
    realB i j k l (fun e => (z e).re) = (B i j k l z).re := by
  simp [realB,B,Complex.mul_re]

omit [DecidableEq ι] in
theorem asStrategy (f : (ι → ℝ) →ₗ[ℝ] ℝ) (x : ι → ℝ) (h : f x ≠ 0)
    {q : ℕ} (hq : Fintype.card ι = q+1) :
    ∃ a : FreeIndex ι q, ∀ y, f y = 0 → y ∈ freeStrategy ι q a := by
  have he : LinearMap.ker f ≠ ⊤ := by
    intro t
    exact h (LinearMap.mem_ker.mp (by rw [t]; trivial))
  have hd := Submodule.finrank_lt he
  rw [finrank_pi,hq] at hd
  exact ⟨⟨_,Nat.le_of_lt_succ hd⟩,fun _ hy => LinearMap.mem_ker.mpr hy⟩

theorem bitword (g : X → ι → Bool) (y : ι → ℝ) (hy : y ∈ targets g) :
    ∃ s : Finset ι, (fun e => (bits s e).re) = y := by
  rcases targets_cases hy with rfl|⟨x,rfl⟩
  · exact ⟨∅,by ext; simp [bits]⟩
  refine ⟨univ.filter fun e => g x e,?_⟩
  funext e
  change _ = bitMatrix g x e
  cases h : g x e <;> simp [bits,h]

omit [DecidableEq ι] in
theorem contraction (x z : V ι) :
    dist (fun e => (x e).re) (fun e => (z e).re) ≤ dist x z := by
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro i
  rw [Real.dist_eq,← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans (by rw [← dist_eq_norm];exact dist_le_pi_dist _ _ _)

end HalfTest
