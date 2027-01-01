import MatchGatePattern
import Mathlib.RingTheory.Jacobson.Ideal
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Algebra.Algebra.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination

namespace MatchGate
variable {R ι : Type*} [CommRing R]

def principal (a : R) : Ideal R := Ideal.span {a}

def SqMod (φ B : R) : Prop :=
  ∃ s : R, IsUnit s ∧ φ-s^2 ∈ principal B

theorem unit_cut {I : Ideal R} (h : I ≤ Ring.jacobson R) {x : R} (hx : x-1 ∈ I) :
    IsUnit x := Ideal.isUnit_of_sub_one_mem_jacobson x (h hx)

theorem product_one {J : Ideal R} {g : ι → R} (hg : ∀ i, g i - 1 ∈ J) (s : Finset ι) :
    (∏ i ∈ s,g i) - 1 ∈ J := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hin ih =>
    rw [Finset.prod_insert hin]
    convert J.add_mem (J.mul_mem_left (g i) ih) (hg i) using 1
    ring

theorem split_span [Fintype ι] {J : Ideal R} {x : ι → R} {z : R}
    (hz : z ∈ J * Ideal.span (Set.range x)) :
    ∃ u : ι → R, (∀ i,u i ∈ J) ∧ (∑ i,u i*x i)=z := by
  refine Submodule.mul_induction_on hz ?_ ?_
  · intro a ha b hb
    obtain ⟨c,rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hb
    refine ⟨fun i => a*c i,fun i => J.mul_mem_right _ ha,?_⟩
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
  · intro a b h k
    obtain ⟨u,hu,rfl⟩ := h
    obtain ⟨v,hv,rfl⟩ := k
    refine ⟨fun i => u i + v i,fun i => J.add_mem (hu i) (hv i),?_⟩
    simp only [add_mul,Finset.sum_add_distrib]

theorem span_units {x y : ι → R} (h : ∀ i, ∃ u : R, IsUnit u ∧ y i = u*x i) :
    Ideal.span (Set.range x) = Ideal.span (Set.range y) := by
  apply le_antisymm
  · refine Ideal.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    obtain ⟨u,hu,he⟩ := h i
    obtain ⟨v,hv⟩ := isUnit_iff_exists_inv.mp hu
    have hy : y i ∈ Ideal.span (Set.range y) := Ideal.subset_span ⟨i,rfl⟩
    change x i ∈ Ideal.span (Set.range y)
    convert (Ideal.span (Set.range y)).mul_mem_right v hy using 1
    rw [he,mul_comm u,mul_assoc,hv,mul_one]
  · refine Ideal.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    obtain ⟨u,hu,he⟩ := h i
    rw [he]
    exact (Ideal.span (Set.range x)).mul_mem_left u (Ideal.subset_span ⟨i,rfl⟩)

end MatchGate
