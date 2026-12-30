import KSFinalGfCut

namespace KSFinal
namespace GraphFour

open Finset CarrierUnion

variable {J T K : Type*} {P : J → Type*}
  [Fintype J] [Fintype K] [∀ j, Fintype (P j)] (task : J → T) (want : K → T)

def Balance (task : J → T) (want : K → T) (z : ∀ j, P j → ℤ) : Prop :=
  ∀ f : Ends T J P → ℤ,
    2 ∣ (∑ j, ∑ s, z j s * jump task f j s) - ∑ k, out f (want k)

omit [Fintype J] in
theorem output_one (w : Function.Injective want) (c : ∀ j, P j) (k : K) :
    (∑ i, out (cut task (want k) c) (want i)) = 1 := by
  classical
  rw [sum_eq_single k]
  · simp [cut_output]
  · intro l _ n
    simp [cut_output,w.ne n]
  simp

theorem row [∀ j, Nonempty (P j)] (w : Function.Injective want)
    {z : ∀ j, P j → ℤ} (h : Balance task want z) (k : K) :
    ∃ j, task j = want k ∧ ∀ s, z j s ≠ 0 := by
  classical
  by_contra! no
  have missing : ∀ j, ∃ s, task j = want k → z j s = 0 := by
    intro j
    by_cases e : task j = want k
    · obtain ⟨s,u⟩ := no j e
      exact ⟨s,fun _ => u⟩
    exact ⟨Classical.choice inferInstance,fun y => (e y).elim⟩
  choose c hc using missing
  have cutTest := h (cut task (want k) c)
  have vanish : (∑ j, ∑ s, z j s * jump task (cut task (want k) c) j s) = 0 := by
    apply sum_eq_zero
    intro j _
    apply sum_eq_zero
    intro s _
    rw [cut_edge]
    split
    · rename_i a
      rw [a.2,hc j a.1,zero_mul]
    exact mul_zero _
  rw [vanish,output_one task want w c k] at cutTest
  omega

end GraphFour
end KSFinal
