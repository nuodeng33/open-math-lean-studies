import QuadricReadDirect
import Mathlib.RingTheory.Noetherian.Basic

namespace QuadricRead

variable {R : Type*} [CommRing R] {N : ℕ → Type*}
  [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
  (s : ∀ i, N i →ₗ[R] N (i+1))

def steps (i : ℕ) : ∀ b : ℕ, N i →ₗ[R] N (i+b)
  | 0 => LinearMap.id
  | b+1 => (s (i+b)).comp (steps i b)

theorem steps_succ (i b : ℕ) (x : N i) :
    steps s i (b+1) x = s (i+b) (steps s i b x) := by
  rw [steps,LinearMap.comp_apply]

theorem steps_onto (h : ∀ i, Function.Surjective (s i)) (b : ℕ) :
    Function.Surjective (steps s 0 b) := by
  induction b with
  | zero => exact Function.surjective_id
  | succ b ih => exact (h (0+b)).comp ih

theorem stable_kernels [IsNoetherian R (N 0)] :
    ∃ a, ∀ b, a ≤ b → (steps s 0 a).ker = (steps s 0 b).ker := by
  let f : ℕ →o Submodule R (N 0) :=
    { toFun := fun i => (steps s 0 i).ker
      monotone' := monotone_nat_of_le_succ fun i =>
        (steps s 0 i).ker_le_ker_comp (s (0+i)) }
  exact monotone_stabilizes_iff_noetherian.mpr inferInstance f

theorem steps_stable [IsNoetherian R (N 0)] (h : ∀ i, Function.Surjective (s i)) :
    ∃ a, ∀ i, a ≤ i → Function.Injective (s i) := by
  obtain ⟨a,ha⟩ := stable_kernels s
  refine ⟨a,fun i hi => ?_⟩
  suffices w : Function.Injective (s (0+i)) by rw [Nat.zero_add] at w; exact w
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro y hy
  obtain ⟨x,rfl⟩ := steps_onto s h i y
  have hs : x ∈ (steps s 0 (i+1)).ker := by rw [LinearMap.mem_ker,steps_succ]; exact hy
  rw [← ha _ (by omega),ha i hi] at hs
  exact hs

theorem all_steps [IsNoetherian R (N 0)] (h : ∀ i, Function.Surjective (s i)) :
    ∃ a, ∀ i, a ≤ i → ∀ b, Function.Injective (steps s i b) := by
  obtain ⟨a,ha⟩ := steps_stable s h
  refine ⟨a,fun i hi b => ?_⟩
  induction b with
  | zero => exact Function.injective_id
  | succ b ih => exact (ha (i+b) (by omega)).comp ih

end QuadricRead
