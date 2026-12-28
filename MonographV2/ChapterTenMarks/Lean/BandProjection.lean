import BandComponents
namespace Chapter10.WeakJacobian.Paper.Pert.Bands
open Set Filter Topology
noncomputable section
open Classical
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
attribute [local irreducible] orderedHeight

theorem coinduced_section {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f:X→Y) (g:Y→X) (hf : Continuous f) (hg : Continuous g) (hr : Function.RightInverse g f) :
    Topology.IsCoinducing f := by
  constructor
  apply TopologicalSpace.ext
  funext s
  apply propext
  rw [isOpen_coinduced]
  constructor
  · exact fun hs => hs.preimage hf
  · intro hs
    have he : g ⁻¹' (f ⁻¹' s)=s := by ext y; simp [hr y]
    rw [←he]
    exact hs.preimage hg

variable {C : Type*} [TopologicalSpace C]
def gapDomain (f : Fin 35→C→ℝ) (j : Fin 34) : Set C :=
  {z | orderedHeight f (lowerIndex j) z < orderedHeight f (upperIndex j) z}
def lo (f : Fin 35→C→ℝ) (j : Fin 34) (z : C) := orderedHeight f (lowerIndex j) z
def hi (f : Fin 35→C→ℝ) (j : Fin 34) (z : C) := orderedHeight f (upperIndex j) z
theorem mid_gap (f : Fin 35→C→ℝ) (j : Fin 34) (p : bandSet f (.inr j)) : p.val.1∈gapDomain f j :=
  p.property.1.trans p.property.2

def midProj (f : Fin 35→C→ℝ) (j : Fin 34) (p : bandSet f (.inr j)) : gapDomain f j :=
  ⟨p.val.1,mid_gap f j p⟩

def midSection (f : Fin 35→C→ℝ) (j : Fin 34) (p : gapDomain f j) : bandSet f (.inr j) :=
  ⟨(p.val,(lo f j p.val+hi f j p.val)/2),by
    have h : lo f j p.val<hi f j p.val := p.property
    change lo f j p.val<_ ∧ _<hi f j p.val
    constructor <;> linarith only [h]⟩

theorem midProj_continuous (f : Fin 35→C→ℝ) (j : Fin 34) : Continuous (midProj f j) :=
  (continuous_fst.comp continuous_subtypeVal).subtype_mk _
theorem midSection_continuous (f : Fin 35→C→ℝ) (hf:∀ i,Continuous (f i)) (j : Fin 34) :
    Continuous (midSection f j) := by
  have h : Continuous (fun p : gapDomain f j => lo f j p.val) :=
    (orderedHeight_continuous f hf _).comp continuous_subtypeVal
  have k : Continuous (fun p : gapDomain f j => hi f j p.val) :=
    (orderedHeight_continuous f hf _).comp continuous_subtypeVal
  exact (continuous_subtypeVal.prodMk ((h.add k).div_const 2)).subtype_mk _

theorem mid_fiber_connected (f : Fin 35→C→ℝ) (j : Fin 34) (p : gapDomain f j) :
    IsConnected ((midProj f j) ⁻¹' {p}) := by
  let T := Ioo (lo f j p.val) (hi f j p.val)
  have h : lo f j p.val < hi f j p.val := p.property
  haveI : ConnectedSpace T := isConnected_iff_connectedSpace.mp (isConnected_Ioo h)
  let k (t : T) : bandSet f (.inr j) := ⟨(p.val,t.val),t.property⟩
  have hk : Continuous k := (continuous_const.prodMk continuous_subtypeVal).subtype_mk _
  have he : k '' univ = midProj f j ⁻¹' {p} := by
    ext q
    constructor
    · rintro ⟨t,_,rfl⟩
      change midProj f j (k t)=p
      rfl
    · intro hq
      have he : q.val.1=p.val := congrArg Subtype.val hq
      have ht : q.val.2∈T := by
        have hq' : lo f j q.val.1<q.val.2 ∧ q.val.2<hi f j q.val.1 := q.property
        rw [he] at hq'
        exact hq'
      refine ⟨⟨q.val.2,ht⟩,mem_univ _,?_⟩
      apply Subtype.ext
      exact Prod.ext he.symm rfl
  rw [←he]
  exact isConnected_univ.image k hk.continuousOn

def midCCEquiv (f : Fin 35→C→ℝ) (hf:∀ i,Continuous (f i)) (j : Fin 34) :
    ConnectedComponents (bandSet f (.inr j)) ≃ ConnectedComponents (gapDomain f j) :=
  ((coinduced_section (midProj f j) (midSection f j) (midProj_continuous f j)
    (midSection_continuous f hf j) (fun p=>rfl)).connectedComponentsHomeomorph (mid_fiber_connected f j)).toEquiv

def capProj (f : Fin 35→C→ℝ) (b : Bool) (p : bandSet f (.inl b)) : C := p.val.1
def capSection (f : Fin 35→C→ℝ) (b : Bool) (p : C) : bandSet f (.inl b) :=
  if h:b then ⟨(p,orderedHeight f lastIndex p+1),by
    subst b; simp only [bandSet,Set.mem_ofPred_eq];exact lt_add_of_pos_right _ zero_lt_one⟩
  else ⟨(p,orderedHeight f firstIndex p-1),by
    have hh : b=false := Bool.eq_false_iff.mpr h
    subst b;simp only [bandSet,Set.mem_ofPred_eq];exact sub_lt_self _ zero_lt_one⟩

theorem capProj_continuous (f : Fin 35→C→ℝ) (b:Bool) : Continuous (capProj f b) :=
  continuous_fst.comp continuous_subtypeVal
theorem capSection_continuous (f : Fin 35→C→ℝ) (hf:∀ i,Continuous (f i)) (b:Bool) :
    Continuous (capSection f b) := by
  cases b
  · exact (continuous_id.prodMk ((orderedHeight_continuous f hf firstIndex).sub continuous_const)).subtype_mk _
  · exact (continuous_id.prodMk ((orderedHeight_continuous f hf lastIndex).add continuous_const)).subtype_mk _
theorem capSection_right (f : Fin 35→C→ℝ) (b:Bool) : Function.RightInverse (capSection f b) (capProj f b) := by
  intro p;cases b<;>rfl

theorem cap_fiber_connected (f : Fin 35→C→ℝ) (b:Bool) (p:C) :
    IsConnected ((capProj f b) ⁻¹' {p}) := by
  cases b with
  | false =>
    let T := Iio (orderedHeight f firstIndex p)
    haveI : ConnectedSpace T := isConnected_iff_connectedSpace.mp isConnected_Iio
    let k (t:T) : bandSet f (.inl false) := ⟨(p,t.val),t.property⟩
    have hk : Continuous k := (continuous_const.prodMk continuous_subtypeVal).subtype_mk _
    have he : k '' univ = capProj f false ⁻¹' {p} := by
      ext q
      constructor
      · rintro ⟨t,_,rfl⟩;rfl
      · intro hq
        have hh : q.val.1=p := hq
        have hq' : q.val.2<orderedHeight f firstIndex q.val.1 := q.property
        rw [hh] at hq'
        refine ⟨⟨q.val.2,hq'⟩,mem_univ _,?_⟩
        exact Subtype.ext (Prod.ext hh.symm rfl)
    rw [←he];exact isConnected_univ.image k hk.continuousOn
  | true =>
    let T := Ioi (orderedHeight f lastIndex p)
    haveI : ConnectedSpace T := isConnected_iff_connectedSpace.mp isConnected_Ioi
    let k (t:T) : bandSet f (.inl true) := ⟨(p,t.val),t.property⟩
    have hk : Continuous k := (continuous_const.prodMk continuous_subtypeVal).subtype_mk _
    have he : k '' univ = capProj f true ⁻¹' {p} := by
      ext q
      constructor
      · rintro ⟨t,_,rfl⟩;rfl
      · intro hq
        have hh : q.val.1=p := hq
        have hq' : orderedHeight f lastIndex q.val.1<q.val.2 := q.property
        rw [hh] at hq'
        refine ⟨⟨q.val.2,hq'⟩,mem_univ _,?_⟩
        exact Subtype.ext (Prod.ext hh.symm rfl)
    rw [←he];exact isConnected_univ.image k hk.continuousOn

def capCCEquiv (f : Fin 35→C→ℝ) (hf:∀ i,Continuous (f i)) (b : Bool) :
    ConnectedComponents (bandSet f (.inl b)) ≃ ConnectedComponents C :=
  ((coinduced_section (capProj f b) (capSection f b) (capProj_continuous f b)
    (capSection_continuous f hf b) (capSection_right f b)).connectedComponentsHomeomorph (cap_fiber_connected f b)).toEquiv

def ccHomeomorph {D E : Type*} [TopologicalSpace D] [TopologicalSpace E] (h : D≃ₜ E) :
    ConnectedComponents D ≃ ConnectedComponents E := by
  apply (h.isQuotientMap.isCoinducing.connectedComponentsHomeomorph ?_).toEquiv
  intro y
  have he : h ⁻¹' {y}={h.symm y} := by ext x;exact h.toEquiv.eq_symm_apply.symm
  rw [he];exact isConnected_singleton

def bandBaseEquiv (f : Fin 35→C→ℝ) (hf : ∀ i,Continuous (f i)) (k : BandIndex) :
    ConnectedComponents (relativeBand f k) ≃
      match k with
      | .inl _ => ConnectedComponents C
      | .inr j => ConnectedComponents (gapDomain f j) := by
  cases k with
  | inl b => exact (ccHomeomorph (relativeHomeomorph f (.inl b))).trans (capCCEquiv f hf b)
  | inr j => exact (ccHomeomorph (relativeHomeomorph f (.inr j))).trans (midCCEquiv f hf j)

#print axioms bandBaseEquiv
end
end Chapter10.WeakJacobian.Paper.Pert.Bands
