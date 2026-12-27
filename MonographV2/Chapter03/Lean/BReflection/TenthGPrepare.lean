import BReflection.TenthGPhysical
namespace MultiplicationBudget.BReflection.TenthG
noncomputable section
set_option maxHeartbeats 3000000
open MultiplicationBudget.BReflection.Ninth (oddIdx evalTerms)
theorem actual_prepare_chart {K : Type} {Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (V : Valuation K Γ) (Q : Fin 10→K) (dir : Bool) (δ : K) (hδ : δ≠0) (hδs : dir=true→ V δ<1)
    (hodd : ∀ i : Fin 3,V (Q (oddIdx i)/(if dir then δ else 1))≤1)
    (heven : ∀ i : Fin 4,V (Q (evenIdx i))≤1) (h6 : Q 6=0) (h9 : Q 9=0)
    (hq : ∀ j,evalTerms (terms j) Q=0) :
    ∃ m : Mode,m.oddDir=dir ∧ ∃ z : Fin 10→V.valuationSubring,
      (∀ i : Fin 3,(z (oddIdx i):K)=Q (oddIdx i)/(if dir then δ else 1)) ∧
      (∀ i : Fin 4,(z (evenIdx i):K)=Q (evenIdx i)) ∧
      (m.cp=false→ (z 7:K)=Q 7) ∧ (m.cp=true→ z 7=0) ∧ z 6=0 ∧ z 9=0 ∧
      ∀ j,evalTerms (chartTerms m j) (IsLocalRing.residue V.valuationSubring ∘ z)=0 := by
  classical
  let R:=V.valuationSubring
  let r:=IsLocalRing.residue R
  let m : Mode:=⟨dir,decide (1<V (Q 7))⟩
  let sc : K:=if dir then δ else 1
  have hsc : sc≠0 := by cases dir <;> simp [sc,hδ]
  have hcp0 : m.cp=false→ V (Q 7)≤1 := by intro h; exact le_of_not_gt (of_decide_eq_false h)
  have hcpp : m.cp=true→ 1<V (Q 7) := by intro h; exact of_decide_eq_true h
  let C : K:=if m.cp then (Q 7)⁻¹ else 1
  have hC0 : C≠0 := by
    by_cases h : m.cp=true
    · have hn : Q 7≠0 := (map_ne_zero V).mp (ne_of_gt (zero_lt_one.trans (hcpp h)))
      simp [C,h,hn]
    · simp [C,h]
  have hCs : m.cp=true→ V C<1 := by intro h; rw [show C=(Q 7)⁻¹ by simp [C,h],map_inv₀]; exact inv_lt_one_of_one_lt₀ (hcpp h)
  have hCi : V C≤1 := by by_cases h : m.cp=true; exact (hCs h).le; simp [C,h,map_one]
  have hδi : V sc≤1 := by by_cases h : dir=true; simpa [sc,h] using (hδs h).le; simp [sc,h,map_one]
  let Du : R:=⟨sc,hδi⟩
  let Cu : R:=⟨C,hCi⟩
  let zr : Fin 10→K:=![Q 0/sc,Q 1,Q 2/sc,Q 3,Q 4,Q 5,0,(if m.cp then 0 else Q 7),Q 8/sc,0]
  have hzr (i : Fin 10) : V (zr i)≤1 := by
    fin_cases i
    · exact hodd 0
    · exact heven 0
    · exact hodd 1
    · exact heven 2
    · exact heven 1
    · exact heven 3
    · change V 0≤1; rw [map_zero]; exact zero_le_one
    · change V (if m.cp then 0 else Q 7)≤1; cases h : m.cp <;> simp [h,hcp0]
    · exact hodd 2
    · change V 0≤1; rw [map_zero]; exact zero_le_one
  let z : Fin 10→R:=fun i=>⟨zr i,hzr i⟩
  have hlift : chartLift m (Du:K) (Cu:K) (fun i=>(z i:K))=Q := by
    funext i; fin_cases i
    · change (if dir then sc else 1)*(Q 0/sc)=Q 0; cases dir <;> simp [sc]
      field_simp [hδ]
    · rfl
    · change (if dir then sc else 1)*(Q 2/sc)=Q 2; cases dir <;> simp [sc]
      field_simp [hδ]
    · rfl
    · rfl
    · rfl
    · change 0=Q 6; exact h6.symm
    · change (if m.cp then C⁻¹ else if m.cp then 0 else Q 7)=Q 7; cases h : m.cp <;> simp [C,h]
    · change (if dir then sc else 1)*(Q 8/sc)=Q 8; cases dir <;> simp [sc]
      field_simp [hδ]
    · change 0=Q 9; exact h9.symm
  have htrans:=chart_transformed_zero V m Du Cu hsc hC0 z (by simpa only [hlift] using hq)
  have hdR : m.oddDir=true→ r Du=0 := by
    intro h; apply (IsLocalRing.residue_eq_zero_iff Du).mpr; apply (Valuation.mem_maximalIdeal_iff K V).mpr; change V sc<1; change dir=true at h; simpa [sc,h] using hδs h
  have hcR : m.cp=true→ r Cu=0 := fun h=>(IsLocalRing.residue_eq_zero_iff Cu).mpr ((Valuation.mem_maximalIdeal_iff K V).mpr (hCs h))
  refine ⟨m,rfl,z,?_,?_,?_,?_,?_,?_,chart_residue_zero r m Du Cu z hdR hcR htrans⟩
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl
  · intro h; change (if m.cp then 0 else Q 7)=Q 7; simp [h]
  · intro h; apply Subtype.ext; change (if m.cp then 0 else Q 7)=0; simp [h]
  · apply Subtype.ext; rfl
  · apply Subtype.ext; rfl
#print axioms actual_prepare_chart
end
end MultiplicationBudget.BReflection.TenthG
