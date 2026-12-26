import FirstSliceDegree019
import Mathlib.RingTheory.Ideal.Operations

/-! In a univariate ideal, if the target and the generators have degree
at most n, it suffices to take multipliers of degree at most n. Reduce
the putative multipliers modulo X times one nonzero generator. This
also treats a nonzero constant generator without an extra convention. -/
namespace MultiplicationBudget.BReflection.TransferWide.System019.Cut.Slice
noncomputable section
open scoped Polynomial
set_option maxHeartbeats 2300000
set_option maxRecDepth 24000

variable {K : Type} [Field K] {ι : Type}

theorem gcdRows_mem (f : ι → K[X]) (s : List ι) :
    gcdRows f s ∈ Ideal.span (Set.range f) := by
  classical
  induction s with
  | nil => exact Ideal.zero_mem _
  | cons i s ih =>
    change EuclideanDomain.gcd (f i) (gcdRows f s) ∈ _
    rw [EuclideanDomain.gcd_eq_gcd_ab]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i,rfl⟩))
      (Ideal.mul_mem_right _ _ ih)

variable [Fintype ι]

theorem gcd_divides_iff (f : ι → K[X]) (p : K[X]) :
    gcdRows f Finset.univ.toList ∣ p ↔ p ∈ Ideal.span (Set.range f) := by
  constructor
  · rintro ⟨q,rfl⟩
    exact Ideal.mul_mem_right _ _ (gcdRows_mem f _)
  · intro h
    let g := gcdRows f Finset.univ.toList
    have hg : Ideal.span (Set.range f) ≤ Ideal.span ({g} : Set K[X]) := by
      apply Ideal.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact Ideal.mem_span_singleton.mpr
        ((divides_gcdRows f Finset.univ.toList g).mp dvd_rfl i (by simp))
    exact Ideal.mem_span_singleton.mp (hg h)

theorem multiplier_bound (f : ι → K[X]) (p : K[X]) {n : ℕ}
    (hf : ∀ i, Cap (f i) n) (hp : Cap p n) :
    p ∈ Ideal.span (Set.range f) ↔
    ∃ c : ι → K[X], (∀ i, Cap (c i) n) ∧ ∑ i, c i * f i=p := by
  classical
  rw [Ideal.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c,hc⟩
    by_cases nonzero : ∃ j, f j≠0
    · obtain ⟨j,hj⟩ := nonzero
      let m := (f j).natDegree
      let r : ι → K[X] := fun i => c i % (Polynomial.X*f j)
      have hdeg : (Polynomial.X*f j).natDegree=m+1 := Polynomial.natDegree_X_mul hj
      have hr (i : ι) : Cap (r i) m := by
        have ht := Polynomial.natDegree_mod_lt (c i)
          (show (Polynomial.X*f j).natDegree≠0 by rw [hdeg]; omega)
        rw [hdeg] at ht
        exact Nat.le_of_lt_succ ht
      let b := ∑ i, r i*f i
      have hb : Cap b (m+n) := by
        exact Polynomial.natDegree_sum_le_of_forall_le Finset.univ (fun i => r i*f i)
          (fun i _ => (hr i).mul (hf i))
      have hb' : Cap (p-b) (m+n) :=
        (hp.sub hb).widen (max_le (Nat.le_add_left _ _) le_rfl)
      have hdiv : f j ∣ p-b := by
        unfold b
        rw [←hc,←Finset.sum_sub_distrib]
        apply Finset.dvd_sum
        intro i _
        rw [←sub_mul]
        apply dvd_mul_of_dvd_left
        unfold r
        rw [EuclideanDomain.mod_eq_sub_mul_div,sub_sub_cancel]
        exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
      obtain ⟨q,hq⟩ := hdiv
      have hqn : Cap q n := by
        by_cases hz : q=0
        · rw [hz]
          exact (Cap.zero K).widen (Nat.zero_le n)
        have hle : (p-b).natDegree ≤ (f j).natDegree+n := hb'
        rw [hq,Polynomial.natDegree_mul hj hz] at hle
        exact Nat.le_of_add_le_add_left hle
      refine ⟨fun i => r i + if i=j then q else 0,?_,?_⟩
      · intro i
        have hr' : Cap (r i) n := (hr i).widen (hf j)
        have hq' : Cap (if i=j then q else 0) n := by
          split
          · exact hqn
          · exact (Cap.zero K).widen (Nat.zero_le _)
        exact (hr'.add hq').widen (max_le le_rfl le_rfl)
      · simp only [add_mul,Finset.sum_add_distrib,ite_mul,zero_mul,Finset.sum_ite_eq',
          Finset.mem_univ,ite_true]
        change b+q*f j=p
        rw [mul_comm q,←hq]
        ring
    · have h0 (i : ι) : f i=0 := Classical.byContradiction (fun h => nonzero ⟨i,h⟩)
      exact ⟨fun _ => 0,fun _ => (Cap.zero K).widen (Nat.zero_le _),
        by simpa only [h0,mul_zero] using hc⟩
  · rintro ⟨c,_,hc⟩
    exact ⟨c,hc⟩

abbrev Pick := Fin 5
abbrev Pair := {ij : Pick × Pick // ij.1 < ij.2}
abbrev ReducedIndex := Pair ⊕ Pick

def pick : Pick → Slot := ![.inl 0,.inl 1,.inr 0,.inr 1,.inr 2]

theorem pick_covers : ∀ i : Slot, i=.inl 2 ∨ ∃ j, pick j=i := by decide +kernel
theorem count_indices : Fintype.card ReducedIndex=15 := by decide +kernel

def testIdx : ReducedIndex → TestIndex
  | .inl ij => .inl (pick ij.val.1,pick ij.val.2)
  | .inr i => .inr (pick i)

variable (a : Slice K)

def selected (i : ReducedIndex) := a.testPoly (testIdx i)

theorem pivot_vanishes : a.vector (.inl 2)=(0,0) := by
  change (a.den*a.lq 2-a.den*a.lq 2,a.den*a.quad 2 0-a.den*a.quad 2 0)=_
  rw [sub_self,sub_self]

theorem same_span :
    Ideal.span (Set.range a.testPoly)=Ideal.span (Set.range a.selected) := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨⟨i,j⟩|i,rfl⟩
    · rcases pick_covers i with rfl|⟨u,rfl⟩
      · simp [testPoly,a.pivot_vanishes]
      rcases pick_covers j with rfl|⟨v,rfl⟩
      · simp [testPoly,a.pivot_vanishes]
      rcases lt_trichotomy u v with h|rfl|h
      · exact Ideal.subset_span ⟨.inl ⟨(u,v),h⟩,rfl⟩
      · rw [testPoly,mul_comm,sub_self]
        exact Ideal.zero_mem _
      have hl : a.testPoly (.inl (pick u,pick v)) =
          -a.selected (.inl ⟨(v,u),h⟩) := by
        simp only [selected,testIdx,testPoly]
        ring
      rw [hl]
      exact Submodule.neg_mem _ (Ideal.subset_span ⟨.inl ⟨(v,u),h⟩,rfl⟩)
    · rcases pick_covers i with rfl|⟨u,rfl⟩
      · simp [testPoly,a.pivot_vanishes]
      · exact Ideal.subset_span ⟨.inr u,rfl⟩
  apply Ideal.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact Ideal.subset_span ⟨testIdx i,rfl⟩

theorem bounded_bezout [IsAlgClosed K] (ha : a.linear) :
    a.excluded ↔ ∃ c : ReducedIndex → K[X],
      (∀ i, Cap (c i) 59) ∧ ∑ i, c i*a.selected i=a.den^59 := by
  rw [bounded_criterion ha,common,gcd_divides_iff,a.same_span]
  exact multiplier_bound a.selected _ (fun i => (test_cap ha (testIdx i)).widen (by decide))
    ((den_cap ha).pow 59)

#print axioms gcd_divides_iff
#print axioms multiplier_bound
#print axioms count_indices
#print axioms same_span
#print axioms bounded_bezout
end
end MultiplicationBudget.BReflection.TransferWide.System019.Cut.Slice
