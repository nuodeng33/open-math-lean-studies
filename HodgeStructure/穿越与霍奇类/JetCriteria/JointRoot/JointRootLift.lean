import JointRootBase
import Mathlib.Data.Fintype.Basic

namespace JointRoot

variable {R ι : Type*} [CommRing R] {I : ι → Ideal R}

theorem liftOne (h : PairwiseOnly I) (i : ι) (s : Finset ι) (z : R)
    (hi : i ∉ s) (hz : ∀ j ∈ s, z ∈ I i ⊔ I j) :
    ∃ x : R, z - x ∈ I i ∧ Vanish I s x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨z, by rw [sub_self]; exact (I i).zero_mem, fun _ hx => by simp at hx⟩
  | @insert j s hj ih =>
    have hij : i ≠ j := fun e => hi (Finset.mem_insert.mpr (Or.inl e))
    have his : i ∉ s := fun hs => hi (Finset.mem_insert_of_mem hs)
    obtain ⟨a, ha, b, hb, c, hc, e⟩ := offTriple h i j s hij his hj
    obtain ⟨u, hu, v, hv, eu⟩ := split (hz j (Finset.mem_insert_self _ _))
    obtain ⟨x, hx, hxs⟩ := ih his fun k hk => hz k (Finset.mem_insert_of_mem hk)
    refine ⟨b*x + c*v, ?_, ?_⟩
    · have ez : z - v ∈ I i := by rw [← eu, add_sub_cancel_right]; exact hu
      have ee : z - (b*x + c*v) = a*z + b*(z-x) + c*(z-v) := by
        calc
          _ = (a+b+c)*z - (b*x + c*v) := by rw [e, one_mul]
          _ = _ := by ring
      rw [ee]
      exact (I i).add_mem ((I i).add_mem ((I i).mul_mem_right _ ha)
        ((I i).mul_mem_left _ hx)) ((I i).mul_mem_left _ ez)
    · intro k hk
      rcases Finset.mem_insert.mp hk with ek | hks
      · subst k
        exact (I j).add_mem ((I j).mul_mem_right _ hb) ((I j).mul_mem_left _ hv)
      · exact (I k).add_mem ((I k).mul_mem_left _ (hxs k hks))
          ((I k).mul_mem_right _ (hc k hks))

theorem glue (h : PairwiseOnly I) {p : ι → R} (hp : Compatible I p) (s : Finset ι) :
    ∃ z : R, ∀ i ∈ s, p i - z ∈ I i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun _ hi => by simp at hi⟩
  | @insert i s hi ih =>
    obtain ⟨z, hz⟩ := ih
    have hc : ∀ j ∈ s, p i - z ∈ I i ⊔ I j := by
      intro j hj
      have he : i ≠ j := fun e => hi (e.symm ▸ hj)
      rw [← sub_add_sub_cancel (p i) (p j) z]
      exact (I i ⊔ I j).add_mem (hp i j he) (Ideal.mem_sup_right (hz j hj))
    obtain ⟨x, hx, ht⟩ := liftOne h i s _ hi hc
    refine ⟨z+x, ?_⟩
    intro j hj
    rw [← sub_sub]
    rcases Finset.mem_insert.mp hj with e | hs
    · subst j
      exact hx
    · exact (I j).sub_mem (hz j hs) (ht j hs)

end JointRoot
