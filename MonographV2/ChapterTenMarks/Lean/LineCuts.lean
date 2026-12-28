import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Tactic
namespace Chapter10.WeakJacobian.Paper.Pert
open Set Filter Topology
noncomputable section
open Classical
def lineGap (s:Finset ℝ) : Option (↥s) → Set ℝ
  | none => {x|∀ b:s, b.val<x}
  | some a => {x| x<a.val ∧ ∀ b:s, b.val<a.val → b.val<x}
theorem gap_open (s:Finset ℝ) (i:Option (↥s)) : IsOpen (lineGap s i) := by
  cases i with
  | none =>
    have eq:lineGap s none=⋂ b:s, Ioi b.val:=by ext; simp [lineGap]
    rw [eq];exact isOpen_iInter_of_finite fun _=>isOpen_Ioi
  | some a =>
    have eq:lineGap s (some a)=Iio a.val∩⋂ b:{z:s // z.val<a.val},Ioi b.val.val:=by ext;simp [lineGap]
    rw [eq];exact isOpen_Iio.inter (isOpen_iInter_of_finite fun _=>isOpen_Ioi)
theorem gap_conn (s:Finset ℝ) (i:Option (↥s)) : IsConnected (lineGap s i) := by
  constructor
  · cases i with
    | none =>
      by_cases hn:s.Nonempty
      · refine ⟨s.max' hn+1,fun b=>?_⟩
        linarith [s.le_max' _ b.property]
      · exact ⟨0,fun b=>False.elim (hn ⟨_,b.property⟩)⟩
    | some a =>
      let t:=s.filter (·<a.val)
      by_cases hn:t.Nonempty
      · have mt:=t.max'_mem hn
        have ma:= (Finset.mem_filter.mp mt).2
        obtain ⟨z,l,r⟩:=exists_between ma
        refine ⟨z,r,fun b h=>lt_of_le_of_lt (t.le_max' _ (Finset.mem_filter.mpr ⟨b.property,h⟩)) l⟩
      · exact ⟨a.val-1,by linarith,fun b h=>False.elim (hn ⟨b.val,Finset.mem_filter.mpr ⟨b.property,h⟩⟩)⟩
  · apply Set.OrdConnected.isPreconnected
    refine ⟨fun {x} hx {y} hy z hz=>?_⟩
    cases i with
    | none => exact fun b=>(hx b).trans_le hz.1
    | some a => exact ⟨hz.2.trans_lt hy.1,fun b h=>(hx.2 b h).trans_le hz.1⟩
theorem gap_disj (s:Finset ℝ) : Pairwise (Function.onFun Disjoint (lineGap s)) := by
  intro i j h
  apply Set.disjoint_left.mpr
  intro x xi xj
  cases i with
  | none =>
    cases j with
    | none => exact h rfl
    | some a => exact (xi a).not_gt xj.1
  | some a =>
    cases j with
    | none => exact (xj a).not_gt xi.1
    | some b =>
      have ab:a.val≠b.val:=fun e=>h (congrArg some (Subtype.ext e))
      rcases lt_or_gt_of_ne ab with ab|ba
      · exact (xj.2 a ab).not_gt xi.1
      · exact (xi.2 b ba).not_gt xj.1
theorem gap_avoids (s:Finset ℝ) (i:Option (↥s)) {x:ℝ} (hx:x∈lineGap s i) : x∉s:=by
  intro xs
  let b:s:=⟨x,xs⟩
  cases i with
  | none => exact lt_irrefl x (hx b)
  | some a => exact lt_irrefl x (hx.2 b hx.1)
theorem gap_covers (s:Finset ℝ) {x:ℝ} (xs:x∉s) : ∃ i,x∈lineGap s i:=by
  let t:=s.filter (x<·)
  by_cases hn:t.Nonempty
  · let a:=t.min' hn
    have am:=Finset.mem_filter.mp (t.min'_mem hn)
    refine ⟨some ⟨a,am.1⟩,am.2,?_⟩
    intro b ba
    have ne:b.val≠x:=fun e=>xs (e ▸ b.property)
    apply lt_of_le_of_ne _ ne
    by_contra! xb
    exact ba.not_ge (t.min'_le _ (Finset.mem_filter.mpr ⟨b.property,xb⟩))
  · refine ⟨none,fun b=>?_⟩
    have ne:b.val≠x:=fun e=>xs (e ▸ b.property)
    exact lt_of_le_of_ne (le_of_not_gt (fun xb=>hn ⟨_,Finset.mem_filter.mpr ⟨b.property,xb⟩⟩)) ne
theorem line_components (s:Finset ℝ):
    Nat.card (ConnectedComponents {x:ℝ // x∉s})=s.card+1:=by
  let X:Type:={x:ℝ // x∉s}
  let U (i:Option (↥s)):Set X:=Subtype.val ⁻¹' lineGap s i
  have op (i):IsOpen (U i):=(gap_open s i).preimage continuous_subtypeVal
  have uni:⋃ i,U i=univ:=Set.iUnion_eq_univ_iff.mpr (fun x=>gap_covers s x.property)
  have dj:Pairwise (Function.onFun Disjoint U):=fun _ _ h=>(gap_disj s h).preimage _
  have cl (i):IsClopen (U i):=by
    let V:=⋃ j:{j:Option (↥s)//j≠i}, U j.val
    apply isClopen_of_disjoint_cover_open (b:=V)
    · intro x _
      obtain ⟨j,hx⟩:=Set.iUnion_eq_univ_iff.mp uni x
      by_cases eq:j=i
      · exact Or.inl (eq ▸ hx)
      · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨j,eq⟩,hx⟩)
    · exact op i
    · exact isOpen_iUnion (fun j=>op j.val)
    · exact Set.disjoint_left.mpr fun _ hi hj=>by
        obtain ⟨j,h⟩:=Set.mem_iUnion.mp hj
        exact Set.disjoint_left.mp (dj j.property.symm) hi h
  have con (i):IsConnected (U i):=by
    have eq:Subtype.val '' U i=lineGap s i:=by
      ext x;exact ⟨fun ⟨_,z,e⟩=>e ▸ z,fun hx=>⟨⟨x,gap_avoids s i hx⟩,hx,rfl⟩⟩
    have hh:=gap_conn s i
    have ind:Topology.IsInducing (Subtype.val:X→ℝ):=⟨rfl⟩
    refine ⟨?_,ind.isPreconnected_image.mp (eq ▸ hh.2)⟩
    obtain ⟨x,hx⟩:=hh.1
    exact ⟨⟨x,gap_avoids s i hx⟩,hx⟩
  have e:=ConnectedComponents.equivOfIsClopenOfIsConnected cl dj uni con
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_option,Fintype.card_coe]
#print axioms line_components
end
end Chapter10.WeakJacobian.Paper.Pert
