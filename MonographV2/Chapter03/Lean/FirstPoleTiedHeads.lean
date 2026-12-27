import FirstPoleTiedMaximum

/-! The physical pivot cannot be postponed beyond a unit. Partition its nine possible locations before any direction is rescaled. -/
namespace MultiplicationBudget.BReflection.Balanced
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 2600000


variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {V : Valuation K Γ} {k : Fin 9} {x : Fin 11 → K}

def oddPos : Fin 3 → Fin 9 := ![1,2,3]
def midPos : Fin 3 → Fin 9 := ![0,4,5]
def topPos : Fin 3 → Fin 9 := ![6,7,8]

theorem ordinal (I : Fin 3 → Fin 9) (J : Fin 3 → Fin 11)
    (h : ∀ i,boundedIdx (I i)=J i)
    (m : ∀ i j : Fin 3, i < j → I i < I j) (p : Physical V k x)
    (i : Fin 3) (e : k=I i) : Axis V x J i := by
  subst k
  constructor
  · rw [←h]
    exact p.pivot
  intro j hj
  rw [←h]
  exact p.prior _ (m _ _ hj)

theorem Physical.odd_axis (p : Physical V k x) (i : Fin 3) (e : k=oddPos i) :
    Axis V x oddIdx i :=
  ordinal oddPos oddIdx (by intro j;fin_cases j <;> rfl) (by decide) p i e

theorem Physical.mid_axis (p : Physical V k x) (i : Fin 3) (e : k=midPos i) :
    Axis V x midIdx i :=
  ordinal midPos midIdx (by intro j;fin_cases j <;> rfl) (by decide) p i e

theorem Physical.top_axis (p : Physical V k x) (i : Fin 3) (e : k=topPos i) :
    Axis V x topIdx i :=
  ordinal topPos topIdx (by intro j;fin_cases j <;> rfl) (by decide) p i e

theorem Physical.early (p : Physical V k x) (i : Fin 9)
    (e : V (x (boundedIdx i))=1) : k ≤ i :=
  le_of_not_gt fun h => e.not_lt (p.prior i h)

theorem Physical.m_case (p : Physical V k x) (u : ∃ j,V (x (oddIdx j))=1) :
    Direction V x false false := by
  by_cases h : k=0
  · subst k
    exact .ma p.pivot u
  obtain ⟨j,hj⟩ := u
  have l : k≤oddPos j := by
    apply p.early
    rw [show boundedIdx (oddPos j)=oddIdx j by fin_cases j <;> rfl,hj]
  have cut : ∀ a : Fin 9, a≠0 → a≤3 → ∃ b,a=oddPos b := by decide
  obtain ⟨i,e⟩ := cut k h (l.trans (show oddPos j≤3 by fin_cases j <;> decide))
  exact .m i (p.prior 0 (by omega)) (p.odd_axis i e)

theorem Physical.no_odd (p : Physical V k x) (t : ∀ j,V (x (oddIdx j))<1) :
    ∀ j,k≠oddPos j := by
  intro i hi
  have h := t i
  rw [(p.odd_axis i hi).atOne,map_one] at h
  exact lt_irrefl _ h

theorem Physical.n_case (p : Physical V k x) (t : ∀ j,V (x (oddIdx j))<1)
    (u : ∃ j,V (x (midIdx j))=1) : ∃ i,Axis V x midIdx i := by
  obtain ⟨j,hj⟩ := u
  have l : k≤midPos j := by
    apply p.early
    rw [show boundedIdx (midPos j)=midIdx j by fin_cases j <;> rfl,hj]
  have cut : ∀ a : Fin 9,(∀ j,a≠oddPos j) → a≤5 → ∃ b,a=midPos b := by decide
  obtain ⟨i,e⟩ := cut k (p.no_odd t) (l.trans (show midPos j≤5 by fin_cases j <;> decide))
  exact ⟨i,p.mid_axis i e⟩

theorem Physical.pq_case (p : Physical V k x) (t : ∀ j,V (x (oddIdx j))<1)
    (u : ∀ j,V (x (midIdx j))<1) : ∃ i,Axis V x topIdx i := by
  have no (i : Fin 3) : k≠midPos i := by
    intro hi
    have h := u i
    rw [(p.mid_axis i hi).atOne,map_one] at h
    exact lt_irrefl _ h
  have cut : ∀ a : Fin 9,(∀ j,a≠oddPos j) → (∀ j,a≠midPos j) → ∃ b,a=topPos b := by decide
  obtain ⟨i,e⟩ := cut k (p.no_odd t) no
  exact ⟨i,p.top_axis i e⟩

theorem Axis.top {i : Fin 3} (a : Axis V x topIdx i) (γ δ : K) :
    Axis V (divide γ δ x) topIdx i := by
  constructor
  · rw [divide_top,a.atOne]
  intro j hj
  rw [divide_top]
  exact a.prior j hj

theorem Axis.mid {i : Fin 3} (a : Axis V x midIdx i) (γ : K) :
    Axis V (divide γ 1 x) midIdx i := by
  constructor
  · rw [divide_mid,div_one,a.atOne]
  intro j hj
  rw [divide_mid,div_one]
  exact a.prior j hj

#print axioms Physical.m_case
#print axioms Physical.n_case
#print axioms Physical.pq_case
#print axioms Axis.top
#print axioms Axis.mid
end
end MultiplicationBudget.BReflection.Balanced
