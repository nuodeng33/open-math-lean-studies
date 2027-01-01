import Mathlib.RingTheory.Ideal.Lattice
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Data.Finset.Insert
import Mathlib.Tactic.Ring

namespace JointRoot

variable {R ι : Type*} [CommRing R]

def Vanish (I : ι → Ideal R) (s : Finset ι) (a : R) : Prop :=
  ∀ x ∈ s, a ∈ I x

def PairwiseOnly (I : ι → Ideal R) : Prop :=
  ∀ i j k : ι, i ≠ j → i ≠ k → j ≠ k → I i ⊔ I j ⊔ I k = ⊤

def Compatible (I : ι → Ideal R) (p : ι → R) : Prop :=
  ∀ i j : ι, i ≠ j → p i - p j ∈ I i ⊔ I j

theorem split {J K : Ideal R} {z : R} (hz : z ∈ J ⊔ K) :
    ∃ a ∈ J, ∃ b ∈ K, a + b = z :=
  Submodule.mem_sup.mp hz

theorem many {I : ι → Ideal R} (J : Ideal R) (s : Finset ι)
    (h : ∀ j ∈ s, J ⊔ I j = ⊤) :
    ∃ a ∈ J, ∃ b : R, Vanish I s b ∧ a + b = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨0, J.zero_mem, 1, fun _ hj => by simp at hj, zero_add _⟩
  | @insert i s _ ih =>
    obtain ⟨a, ha, b, hb, e⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    obtain ⟨x, hx, y, hy, f⟩ :=
      split ((Ideal.eq_top_iff_one _).mp (h i (Finset.mem_insert_self i s)))
    refine ⟨a + b*x, J.add_mem ha (J.mul_mem_left b hx), b*y, ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with eij | hjs
      · subst j
        exact (I i).mul_mem_left _ hy
      · exact (I j).mul_mem_right _ (hb j hjs)
    · rw [add_assoc, ← mul_add, f, mul_one, e]

theorem offTriple {I : ι → Ideal R} (h : PairwiseOnly I)
    (i j : ι) (s : Finset ι) (hij : i ≠ j)
    (hi : i ∉ s) (hj : j ∉ s) :
    ∃ a ∈ I i, ∃ b ∈ I j, ∃ c : R, Vanish I s c ∧ a + b + c = 1 := by
  obtain ⟨t, ht, c, hc, e⟩ := many (I i ⊔ I j) s (I := I) fun k hk =>
    h i j k hij (fun e => hi (e.symm ▸ hk)) (fun e => hj (e.symm ▸ hk))
  obtain ⟨a, ha, b, hb, rfl⟩ := split ht
  exact ⟨a, ha, b, hb, c, hc, e⟩

end JointRoot
