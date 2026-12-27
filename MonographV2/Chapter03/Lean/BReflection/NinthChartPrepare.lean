import BReflection.NinthPhysicalNorm
import BReflection.NinthChartResidue
namespace MultiplicationBudget.BReflection.Ninth
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
theorem actual_prepare_chart {K : Type} {Γ : Type*} [Field K] [CharZero K] [LinearOrderedCommGroupWithZero Γ]
    (V : Valuation K Γ) (Q : Fin 10→K) (dir : Bool) (δ : K) (hδ : δ≠0) (hδs : dir=true→ V δ<1)
    (hodd : ∀ i : Fin 3,V (Q (oddIdx i)/(if dir then δ else 1))≤1)
    (heven : ∀ i : Fin 5,V (Q (evenIdx i))≤1)
    (hq : ∀ j,nrows (Scaled.ofVec Q) j=0) :
    ∃ m : Mode, m.oddDir=dir ∧ ∃ z : Fin 10→V.valuationSubring,
      (∀ i : Fin 3,(z (oddIdx i):K)=Q (oddIdx i)/(if dir then δ else 1)) ∧
      (∀ i : Fin 5,(z (evenIdx i):K)=Q (evenIdx i)) ∧
      (m.up=false→ (z 6:K)=Q 6) ∧ (m.cp=false→ (z 7:K)=Q 7) ∧
      (m.up=true→ z 6=0) ∧ (m.cp=true→ z 7=0) ∧
      (∀ j,evalTerms (chartTerms m j) (IsLocalRing.residue V.valuationSubring ∘ z)=0) := by
  classical
  let R:=V.valuationSubring
  let r:=IsLocalRing.residue R
  let m : Mode:=⟨dir,decide (1<V (Q 6)),decide (1<V (Q 7))⟩
  let sc : K:=if dir then δ else 1
  have hsc : sc≠0 := by cases dir <;> simp [sc,hδ]
  have hup0 : m.up=false→ V (Q 6)≤1 := by intro h; exact le_of_not_gt (of_decide_eq_false h)
  have hcp0 : m.cp=false→ V (Q 7)≤1 := by intro h; exact le_of_not_gt (of_decide_eq_false h)
  have hupp : m.up=true→ 1<V (Q 6) := by intro h; exact of_decide_eq_true h
  have hcpp : m.cp=true→ 1<V (Q 7) := by intro h; exact of_decide_eq_true h
  let U : K:=if m.up then (Q 6)⁻¹ else 1
  let C : K:=if m.cp then (Q 7)⁻¹ else 1
  have hU0 : U≠0 := by
    by_cases h : m.up=true
    · have hn : Q 6≠0 := (map_ne_zero V).mp (ne_of_gt (zero_lt_one.trans (hupp h)))
      simp [U,h,hn]
    · simp [U,h]
  have hC0 : C≠0 := by
    by_cases h : m.cp=true
    · have hn : Q 7≠0 := (map_ne_zero V).mp (ne_of_gt (zero_lt_one.trans (hcpp h)))
      simp [C,h,hn]
    · simp [C,h]
  have hUs : m.up=true→ V U<1 := by
    intro h; rw [show U=(Q 6)⁻¹ by simp [U,h],map_inv₀]; exact inv_lt_one_of_one_lt₀ (hupp h)
  have hCs : m.cp=true→ V C<1 := by
    intro h; rw [show C=(Q 7)⁻¹ by simp [C,h],map_inv₀]; exact inv_lt_one_of_one_lt₀ (hcpp h)
  have hUi : V U≤1 := by by_cases h : m.up=true; exact (hUs h).le; simp [U,h,map_one]
  have hCi : V C≤1 := by by_cases h : m.cp=true; exact (hCs h).le; simp [C,h,map_one]
  let δ' : K:=if dir then δ else 1
  have hδ' : δ'≠0:=hsc
  have hδi : V δ'≤1 := by by_cases h : dir=true; simpa [δ',h] using (hδs h).le; simp [δ',h,map_one]
  let Du : R:=⟨δ',hδi⟩
  let Uu : R:=⟨U,hUi⟩
  let Cu : R:=⟨C,hCi⟩
  let zr : Fin 10→K:=![Q 0/sc,Q 1,Q 2/sc,Q 3,Q 4,Q 5,(if m.up then 0 else Q 6),(if m.cp then 0 else Q 7),Q 8/sc,Q 9]
  have hzr (i : Fin 10) : V (zr i)≤1 := by
    fin_cases i
    · exact hodd 0
    · exact heven 0
    · exact hodd 1
    · exact heven 2
    · exact heven 1
    · exact heven 3
    · change V (if m.up then 0 else Q 6)≤1; cases h : m.up <;> simp [h,hup0]
    · change V (if m.cp then 0 else Q 7)≤1; cases h : m.cp <;> simp [h,hcp0]
    · exact hodd 2
    · exact heven 4
  let z : Fin 10→R:=fun i=>⟨zr i,hzr i⟩
  have hlift : chartLift m (Du:K) (Uu:K) (Cu:K) (fun i=>(z i:K))=Q := by
    funext i; fin_cases i <;> simp [chartLift,oddScale,m,z,zr,Du,Uu,Cu,δ',sc,U,C]
    · cases dir <;> simp
      field_simp [hδ]
    · cases dir <;> simp
      field_simp [hδ]
    · split <;> simp_all
    · split <;> simp_all
    · cases dir <;> simp
      field_simp [hδ]
  have he : ∀ j,evalTerms (terms j) Q=0 := by intro j; have h:=ninthTerms_eval (Scaled.ofVec Q) j; rwa [Scaled.vec_ofVec,hq j,mul_zero] at h
  have htrans := chart_transformed_zero V m Du Uu Cu hδ' hU0 hC0 z (by simpa only [hlift] using he)
  have hdR : m.oddDir=true→ r Du=0 := by
    intro h; apply (IsLocalRing.residue_eq_zero_iff Du).mpr; apply (Valuation.mem_maximalIdeal_iff K V).mpr; change V δ'<1; change dir=true at h; simpa [δ',h] using hδs h
  have huR : m.up=true→ r Uu=0 := fun h=>(IsLocalRing.residue_eq_zero_iff Uu).mpr ((Valuation.mem_maximalIdeal_iff K V).mpr (hUs h))
  have hcR : m.cp=true→ r Cu=0 := fun h=>(IsLocalRing.residue_eq_zero_iff Cu).mpr ((Valuation.mem_maximalIdeal_iff K V).mpr (hCs h))
  refine ⟨m,rfl,z,?_,?_,?_,?_,?_,?_,chart_residue_zero r m Du Uu Cu z hdR huR hcR htrans⟩
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl
  · intro h; change (if m.up then 0 else Q 6)=Q 6; simp [h]
  · intro h; change (if m.cp then 0 else Q 7)=Q 7; simp [h]
  · intro h; apply Subtype.ext; change (if m.up then 0 else Q 6)=0; simp [h]
  · intro h; apply Subtype.ext; change (if m.cp then 0 else Q 7)=0; simp [h]
#print axioms actual_prepare_chart
end
end MultiplicationBudget.BReflection.Ninth
