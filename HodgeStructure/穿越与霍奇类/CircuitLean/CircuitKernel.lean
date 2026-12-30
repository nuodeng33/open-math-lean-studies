import CircuitSingleton

/-! The single relation of the labels leaves exactly one unobservable
coefficient pattern. All other coefficients are individually recoverable. -/

namespace CircuitLabels

open Finset
noncomputable section

variable {I R : Type*} [Fintype I] [LinearOrder I] [CommRing R]

def Supported (a : Row I → R) := ∀ m, a m ≠ 0 → Valid m

def residual (x : R) (m : Row I) : R := by
  classical
  exact if ∃ i j, m = pair i j then x else 0

@[simp] theorem residual_pair (x : R) (i j : I) : residual x (pair i j) = x := by
  classical
  have he : ∃ u v, pair i j = pair u v := ⟨i,j,rfl⟩
  simp [residual,he]

theorem blind (x : R) : Invisible (residual (I := I) x) := by
  classical
  intro S q hq
  by_cases hs : ∃ i, S = {i}
  · obtain ⟨i,rfl⟩ := hs
    rw [only_pairs]
    simp only [residual_pair,←mul_sum,hq _ (mem_singleton_self i),mul_zero]
  · apply sum_eq_zero
    intro m _
    by_cases hp : ∃ i j, m = pair i j
    · obtain ⟨i,j,rfl⟩ := hp
      have hh : ¬Hit (pair i j) S := by
        intro h
        rcases pair_shape h with e|e
        · exact hs ⟨_,e⟩
        · exact hs ⟨_,e⟩
      simp [weight,hh]
    · simp [residual,hp]

theorem invisible_value {a : Row I → R} (h : Invisible a) (ha : Supported a)
    (r : I) (m : Row I) : a m = residual (a (pair r r)) m := by
  classical
  by_cases hp : ∃ i j, m = pair i j
  · obtain ⟨i,j,rfl⟩ := hp
    rw [residual_pair,common_slope h r i j]
  rw [residual,ite_eq_right hp]
  by_contra hne
  obtain ⟨S,hs⟩ := some_hit (ha m hne)
  have ok : Away S := by
    by_contra no
    obtain ⟨i,rfl⟩ := singleton_of_not_away no
    exact hp ⟨i,_,hit_pair hs⟩
  obtain ⟨q,hq,eq⟩ := centre hs ok a
  exact hne (eq.symm.trans (h _ _ hq))

theorem one_relation {a : Row I → R} (ha : Supported a) (r : I) :
    Invisible a ↔ ∃! x, a = residual x := by
  constructor
  · intro h
    refine ⟨a (pair r r),funext (invisible_value h ha r),?_⟩
    intro y eq
    rw [eq,residual_pair]
  · rintro ⟨x,rfl,_⟩
    exact blind x

theorem independent {a : Row I → R} (ha : Supported a)
    (h : ∀ S q, table a S q = 0) : a = 0 := by
  funext m
  by_contra ne
  obtain ⟨S,hs⟩ := some_hit (ha m ne)
  obtain ⟨q,eq⟩ := plain hs a
  exact ne (eq.symm.trans (h _ _))

theorem replace_one {a : Row I → R} (ha : Supported a) (r : I)
    (deleted : a (pair r r) = 0) {u : R} (trace : -u = 0)
    (extra : Finset I → (I → I → R) → R)
    (readout : ∀ S q, Centered S q → table a S q + u * extra S q = 0) :
    u = 0 ∧ a = 0 := by
  have hu := neg_eq_zero.mp trace
  subst u
  have h : Invisible a := fun S q hq => by simpa using readout S q hq
  obtain ⟨x,hx,_⟩ := (one_relation ha r).mp h
  rw [hx,residual_pair] at deleted
  subst x
  refine ⟨rfl,?_⟩
  rw [hx]
  funext m
  simp [residual]

end
end CircuitLabels
