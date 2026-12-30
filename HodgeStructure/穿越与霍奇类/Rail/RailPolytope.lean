import RailRigidity
import Mathlib.Analysis.Convex.Combination

namespace QuiverTransport
open Module Finset
noncomputable section

variable {K I J : Type*} [Field K] {V : I → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
  {E : I → I → Type*}
  {A : ∀ i j, E i j → (V i →ₗ[K] V j)}
  {B : ∀ i j, E i j → ((J → V i) →ₗ[K] (J → V j))}
  {S : ∀ i, Submodule K (J → V i)}
  {U : ∀ i, Submodule K (V i)}

def profiles (A : ∀ i j, E i j → (V i →ₗ[K] V j)) (r : ℕ) : Set (I → ℝ) :=
  {x | ∃ U, Follows A U ∧ x = fun i => (r : ℝ) * width (U i)}


variable [Fintype J] [∀ i, FiniteDimensional K (V i)] {n : ℕ}

theorem polytope [Nonempty J] (h : Covers A B) (hd : ∀ i, finrank K (V i) ≤ n) :
    convexHull ℝ (profiles B 1) = convexHull ℝ (profiles A (Fintype.card J)) := by
  apply le_antisymm
  · apply convexHull_min _ (convex_convexHull _ _)
    rintro x ⟨S,hs,rfl⟩
    let N := Fintype.card J * n.factorial
    have hp : (0 : ℝ) < N := by unfold N; positivity
    let y := fun k i => (Fintype.card J : ℝ) * width (sectionAt n S k i)
    let a := fun _k : ℕ => (N : ℝ)⁻¹
    have hz : ∑ k ∈ range N, a k = 1 := by
      rw [sum_const,card_range,nsmul_eq_mul]
      exact mul_inv_cancel₀ hp.ne'
    have hx (k : ℕ) (_ : k ∈ range N) : y k ∈ convexHull ℝ (profiles A (Fintype.card J)) :=
      subset_convexHull ℝ _ ⟨_,downward h hd hs k,rfl⟩
    have he : ∑ k ∈ range N, a k • y k = fun i => ((1 : ℕ) : ℝ) * width (S i) := by
      funext i
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,y,a,← Finset.mul_sum,
        ← Nat.cast_sum,N,recover hd,Nat.cast_mul,Nat.cast_one,one_mul]
      rw [← mul_assoc (Fintype.card J : ℝ),← mul_assoc,inv_mul_cancel₀ (by positivity),one_mul]
    exact he ▸ (convex_convexHull ℝ _).sum_mem (fun _ _ => inv_nonneg.mpr hp.le) hz hx
  · apply convexHull_min _ (convex_convexHull _ _)
    rintro x ⟨U,hu,rfl⟩
    exact subset_convexHull ℝ _ ⟨_,upward h hu,by
      funext i
      simp [expand,width_copies]⟩

end
end QuiverTransport
