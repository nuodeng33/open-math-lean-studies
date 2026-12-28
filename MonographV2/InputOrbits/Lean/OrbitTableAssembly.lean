import OrbitTableBase

/-! Assemble the two examples without assigning either last density maximum. -/

namespace MF25.FullOrbit
open Polynomial StructureCompetition.PencilSelection StructureCompetition.PrefixFamilies
open scoped Polynomial
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 10000


theorem double_maxima_of
    (hA : domain 20 ⊆ attainable spaceA 1 20)
    (hB : (interior (attainable spaceB 2 34)).Nonempty) :
    Maxima double 6 4 20 34 := by
  have hit : domain 20 ⊆ double 1 20 := hA.trans Set.subset_union_left
  have exact20 : double 1 20 = domain 20 :=
    Set.Subset.antisymm (Set.union_subset in_domain in_domain) hit
  exact maxima_of_data double double_zero_maxima exact20 double_one_bound
    ((hA.trans (attainable_pad _ (by decide : 1≤2) _)).trans Set.subset_union_left)
    (hB.mono (interior_mono Set.subset_union_right)) both_upper_two

theorem single_maxima_of
    (hS : domain 32 ⊆ attainable spaceS 1 32)
    (hV : (interior (attainable spaceS 2 56)).Nonempty) :
    Maxima single 8 7 32 56 :=
  maxima_of_data single single_zero_maxima (Set.Subset.antisymm in_domain hS)
    single_one_bound (hS.trans (attainable_pad _ (by decide : 1≤2) _)) hV single_upper_two

def Switch : Prop :=
  (interior (attainable spaceA 0 6)).Nonempty ∧
  interior (closure (attainable spaceB 0 6)) = ∅ ∧
  interior (closure (attainable spaceA 2 34)) = ∅ ∧
  (interior (attainable spaceB 2 34)).Nonempty ∧
  ∀ W : Reg, W = spaceA ∨ W = spaceB →
    ¬ ((interior (closure (attainable W 0 6))).Nonempty ∧
      (interior (closure (attainable W 2 34))).Nonempty)

theorem switch_of (hB : (interior (attainable spaceB 2 34)).Nonempty) : Switch := by
  have a : (interior (attainable spaceA 0 6)).Nonempty := by
    rw [attainable_zero]
    exact OrbitZero.A_open_six
  have b : interior (closure (attainable spaceB 0 6)) = ∅ := by
    rw [attainable_zero]
    exact OrbitZero.B_six_nowhere
  refine ⟨a,b,A_34_nowhere,hB,?_⟩
  rintro W (rfl|rfl) ⟨z,t⟩
  · rw [A_34_nowhere] at t
    exact Set.not_nonempty_empty t
  rw [b] at z
  exact Set.not_nonempty_empty z

def Degrees (T : Menu) (x y k z : ℕ) : Prop :=
  D T 0 = x ∧ D T 1 = k ∧ D T 2 = z ∧
  d T 0 = y ∧ d T 1 = k ∧ k ≤ d T 2 ∧ d T 2 ≤ z ∧
  D T 0 + D T 2 = 2 * D T 1 ∧ d T 0 + z < 2 * d T 1 ∧
  d T 0 + d T 2 < 2 * d T 1

theorem Maxima.degrees {T : Menu} {x y k z : ℕ} (h : Maxima T x y k z)
    (op : x + z = 2*k) (de : y + z < 2*k) : Degrees T x y k z := by
  have u : D T 0 = x := h.zero_open.csSup_eq
  have v : D T 1 = k := h.one_open.csSup_eq
  have w : D T 2 = z := h.two_open.csSup_eq
  have a : d T 0 = y := h.zero_dense.csSup_eq
  have b : d T 1 = k := h.one_dense.csSup_eq
  obtain ⟨l,m⟩ := h.last_bounds
  exact ⟨u,v,w,a,b,l,m,by omega,by omega,by omega⟩

structure Counterexamples : Prop where
  sixA : Program initial 6 spaceA
  sixB : Program initial 6 spaceB
  twelve : Program initial 12 spaceS
  both : Maxima double 6 4 20 34
  one : Maxima single 8 7 32 56
  both_degrees : Degrees double 6 4 20 34
  one_degrees : Degrees single 8 7 32 56
  change : Switch
  exact20 : ∀ p : ℝ[X], p.natDegree = 20 → reach spaceA 1 p ∧ line initial 7 p
  exact32 : ∀ p : ℝ[X], p.natDegree = 32 → reach spaceS 1 p ∧ line initial 13 p

theorem counterexamples_of
    (hA : domain 20 ⊆ attainable spaceA 1 20)
    (hS : domain 32 ⊆ attainable spaceS 1 32)
    (hB : (interior (attainable spaceB 2 34)).Nonempty)
    (hV : (interior (attainable spaceS 2 56)).Nonempty) :
    Counterexamples := by
  have a := double_maxima_of hA hB
  have s := single_maxima_of hS hV
  refine ⟨buildA,buildB,buildS,a,s,a.degrees (by decide) (by decide),
    s.degrees (by decide) (by decide),switch_of hB,?_,?_⟩
  · intro p hp
    have h := extract_target hA (by decide) hp
    exact ⟨h,h.program buildA⟩
  intro p hp
  have h := extract_target hS (by decide) hp
  exact ⟨h,h.program buildS⟩

theorem Counterexamples.strict (h : Counterexamples) :
    d double 0 + d double 2 < 2*d double 1 ∧
    d single 0 + d single 2 < 2*d single 1 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,l⟩ := h.both_degrees
  obtain ⟨_,_,_,_,_,_,_,_,_,m⟩ := h.one_degrees
  exact ⟨l,m⟩

#print axioms double_maxima_of
#print axioms single_maxima_of
#print axioms switch_of
#print axioms Maxima.degrees
#print axioms counterexamples_of
#print axioms Counterexamples.strict

end
end MF25.FullOrbit
