import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Two surviving values after cancelling equal entries in pairs. -/

namespace MatchGate
universe u
variable {ι : Type*} {K : Type u} [DecidableEq ι]

def Gate (s : Finset ι) (f : ι → K) : Prop :=
  ∃ i ∈ s, ∃ j ∈ s, f i ≠ f j ∧
    ∀ (M : Type u) [CommMonoid M] (g : K → M),
      ∃ z : M, (∏ a ∈ s, g (f a)) = g (f i)*g (f j)*z^2

theorem two {i j : ι} {f : ι → K} (hij : i ≠ j) (hf : f i ≠ f j) :
    Gate {i,j} f := by
  refine ⟨i,by simp,j,by simp,hf,?_⟩
  intro M inst g
  exact ⟨1,by simp [hij]⟩

theorem move {s : Finset ι} {i j : ι} {f : ι → K} (hi : i ∈ s)
    (hj : j ∈ s.erase i) (he : f i = f j) (h : Gate ((s.erase i).erase j) f) :
    Gate s f := by
  obtain ⟨a,ha,b,hb,hab,hh⟩ := h
  refine ⟨a,Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha),b,
    Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb),hab,?_⟩
  intro M inst g
  obtain ⟨z,hz⟩ := hh M g
  refine ⟨z*g (f j),?_⟩
  rw [← Finset.prod_erase_mul s _ hi, ← Finset.prod_erase_mul (s.erase i) _ hj, hz,
      he, mul_pow, pow_two (g (f j))]
  ac_rfl

variable [Field K] [CharZero K]

theorem spike {s : Finset ι} {i j : ι} {f : ι → K} {m : ℕ}
    (hi : i ∈ s) (hj : j ∈ s.erase i) (hc : s.card = 2*(m+1))
    (h : ∀ a ∈ s, f a = if a = i then 2 else 0) : Gate s f := by
  have hj' := Finset.mem_of_mem_erase hj
  have hjn := (Finset.mem_erase.mp hj).1
  have hf : f i ≠ f j := by rw [h i hi, h j hj']; simp [hjn]
  refine ⟨i,hi,j,hj',hf,?_⟩
  intro M inst g
  refine ⟨g 0 ^ m,?_⟩
  have hp : (∏ a ∈ s.erase i, g (f a)) = g 0 ^ (2*m+1) := by
    calc
      _ = ∏ _a ∈ s.erase i, g (0:K) := by
        refine Finset.prod_congr rfl ?_
        intro a ha
        rw [h a (Finset.mem_of_mem_erase ha), ite_eq_right (Finset.mem_erase.mp ha).1]
      _ = _ := by
        rw [Finset.prod_const, Finset.card_erase_of_mem hi, hc]
        congr 1
  rw [← Finset.prod_erase_mul s _ hi, hp, h j hj', ite_eq_right hjn, pow_succ,
      mul_comm 2 m, pow_mul]
  ac_rfl

end MatchGate
