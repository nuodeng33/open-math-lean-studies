import FermatWordWeights
import Mathlib.Algebra.Module.BigOperators

namespace FermatWord

variable {d : ℕ} [NeZero d] {A : Type} [AddCommGroup A]

/-- The level-d signed atoms at primitive jumps with denominator s. -/
def test (m s : ℕ) (a b : ZMod d) : Prop :=
  s ∣ m ∧ ((m/s : ℕ) : ZMod d) * b = a

instance testDec (m s : ℕ) (a b : ZMod d) : Decidable (test m s a b) := by
  unfold test
  infer_instance

theorem expand (f : ZMod d → A) (m : ℕ) (hm : 0 < m) (a : ZMod d)
    (S : Finset ℕ) (hS : m.divisors ⊆ S) :
    (∑ s ∈ S, ∑ b : ZMod d,
      if test m s a b then weight f s b else 0) = f a := by
  have rest (s : ℕ) (_hs : s ∈ S) (hns : s ∉ m.divisors) :
      (∑ b : ZMod d, if test m s a b then weight f s b else 0) = 0 := by
    have nd : ¬s ∣ m := fun hv => hns (Nat.mem_divisors.mpr ⟨hv,hm.ne'⟩)
    simp [test,nd]
  rw [← Finset.sum_subset hS rest]
  refine Eq.trans ?_ (recover f m hm a)
  apply Finset.sum_congr rfl
  intro s hs
  simp only [test, Nat.dvd_of_mem_divisors hs, true_and, push]

variable {I : Type} [Fintype I]

def Jumps (m : I → ℕ) (a : I → ZMod d) (c : I → ℤ) : Prop :=
  ∀ s : ℕ, 0 < s → ∀ b : ZMod d, Allowed d s b →
    (∑ i : I, if test (m i) s (a i) b then c i else 0) = 0

theorem at_jump (f : ZMod d → A) (hf : Distributed f)
    (m : I → ℕ) (a : I → ZMod d) (ha : ∀ i, a i ≠ 0) (c : I → ℤ)
    (hj : Jumps m a c) (s : ℕ) (hs : 0 < s) (b : ZMod d) :
    (∑ i : I, c i • (if test (m i) s (a i) b then weight f s b else 0)) = 0 := by
  by_cases hb : b = 0
  · apply Finset.sum_eq_zero
    intro i _
    simp [hb, test, Ne.symm (ha i)]
  by_cases hu : Allowed d s b
  · have eqn := congrArg (fun n : ℤ => n • weight f s b) (hj s hs b hu)
    simp only [Finset.sum_smul, zero_smul] at eqn
    refine Eq.trans ?_ eqn
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : test (m i) s (a i) b <;> simp [h]
  · unfold Allowed at hu
    push Not at hu
    obtain ⟨p,hp,hps,hpd,hpb⟩ := hu
    simp [weight_zero f hf s hs b hb p hp hps hpd hpb]

theorem distributed_jumps (f : ZMod d → A) (hf : Distributed f)
    (m : I → ℕ) (hm : ∀ i, 0 < m i) (a : I → ZMod d) (ha : ∀ i, a i ≠ 0)
    (c : I → ℤ) (hj : Jumps m a c) :
    (∑ i : I, c i • f (a i)) = 0 := by
  let S := Finset.univ.biUnion (fun i : I => (m i).divisors)
  have hS (i : I) : (m i).divisors ⊆ S := Finset.subset_biUnion_of_mem (fun j : I => (m j).divisors) (Finset.mem_univ i)
  have expd (i : I) := expand f (m i) (hm i) (a i) S (hS i)
  simp_rw [← expd, Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro s hs
  obtain ⟨i,_,hs'⟩ := Finset.mem_biUnion.mp hs
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun b _ => at_jump f hf m a ha c hj s (Nat.pos_of_mem_divisors hs') b

end FermatWord
