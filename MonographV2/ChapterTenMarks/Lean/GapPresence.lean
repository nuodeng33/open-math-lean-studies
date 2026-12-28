import BandSets
namespace Chapter10.WeakJacobian.Paper.Pert.Bands
open Set Filter Topology Finset
noncomputable section
open Classical
attribute [local irreducible] orderedHeight
def gapHoles {C:Type*} (f:Fin 35→C→ℝ) (j:Fin 34):Set C:=
  {z | orderedHeight f (lowerIndex j) z=orderedHeight f (upperIndex j) z}
theorem phys_circle_preconnected : PreconnectedSpace (circleSet 1) :=by
  let P (x y:ℝ)(h:x^2+y^2=1^2):circleSet 1:=⟨(x,y),h⟩
  let a:=P 1 0 (by norm_num)
  let b:=P (-1) 0 (by norm_num)
  let c:=P 0 1 (by norm_num)
  have ne1:a≠b:=fun e=>by have := congrArg (fun x:circleSet 1=>x.val.1) e;norm_num[a,b,P] at this
  have ca:c≠a:=fun e=>by have := congrArg (fun x:circleSet 1=>x.val.1) e;norm_num[a,c,P] at this
  have cb:c≠b:=fun e=>by have := congrArg (fun x:circleSet 1=>x.val.1) e;norm_num[b,c,P] at this
  have conn (p:circleSet 1):IsPreconnected {x:circleSet 1|x≠p}:=by
    obtain ⟨e⟩:=punctured_circle_equiv 1 (by norm_num) p
    apply isPreconnected_iff_preconnectedSpace.mpr
    exact (e.symm.surjective.connectedSpace e.symm.continuous).toPreconnectedSpace
  have he:{x:circleSet 1|x≠a} ∪ {x:circleSet 1|x≠b}=Set.univ:=by
    ext x;simp only [Set.mem_union,mem_ofPred_eq,Set.mem_univ,iff_true]
    by_cases h:x=a;exact Or.inr (h ▸ ne1);exact Or.inl h
  exact preconnectedSpace_iff_univ.mpr (he ▸ (conn a).union c ca cb (conn b))
theorem gapHoles_nonempty {C:Type*} [TopologicalSpace C] [PreconnectedSpace C] [Nonempty C]
    (f:Fin 35→C→ℝ)(hf:∀ i,Continuous (f i))
    (cross:∀ i j:Fin 35,i≠j→∃ z,f i z=f j z) (k:Fin 34) : (gapHoles f k).Nonempty:=by
  by_contra h
  let L:=orderedHeight f (lowerIndex k)
  let U:=orderedHeight f (upperIndex k)
  have sep(x:C):L x<U x:=by
    refine lt_of_le_of_ne (orderedHeight_mono f x (by change k.val≤k.val+1;omega)) ?_
    intro e;exact h ⟨x,e⟩
  let m:C→ℝ:=fun x=>(L x+U x)/2
  have cm:Continuous m:=((orderedHeight_continuous f hf _).add (orderedHeight_continuous f hf _)).div_const 2
  have within (x:C):(x,m x)∈bandSet f (.inr k):=by change L x<(L x+U x)/2 ∧ (L x+U x)/2<U x;constructor <;> linarith[sep x]
  have ne (i:Fin 35)(x:C):m x≠f i x:=band_avoids f _ (within x) i
  let x₀:C:=Classical.choice inferInstance
  obtain ⟨a,ha⟩:=orderedHeight_attained f (lowerIndex k) x₀
  obtain ⟨b,hb⟩:=orderedHeight_attained f (upperIndex k) x₀
  have al:f a x₀<m x₀:=ha ▸ (within x₀).1
  have bl:m x₀<f b x₀:=hb ▸ (within x₀).2
  have ab:a≠b:= by intro e;exact (lt_asymm al) (e ▸ bl)
  have cl (i:Fin 35):IsClopen {x:C | f i x<m x}:=by
    constructor
    · have eq:{x:C | f i x<m x}={x:C | f i x≤m x}:=by ext x;change f i x<m x ↔ f i x≤m x;exact ⟨le_of_lt,fun e=>e.lt_of_ne (ne i x).symm⟩
      rw[eq];exact isClosed_le (hf i) cm
    · exact isOpen_lt (hf i) cm
  have full:= (cl a).eq_univ ⟨x₀,al⟩
  have empty: {x:C | f b x<m x}=∅:=by
    rcases isClopen_iff.mp (cl b) with e|e
    · exact e
    · have mem:x₀∈({x:C | f b x<m x}) := e ▸ Set.mem_univ _
      exact False.elim ((lt_asymm bl) mem)
  obtain ⟨x,e⟩:=cross a b ab
  have ah:x∈{x:C|f a x<m x}:=full ▸ Set.mem_univ _
  have bh:x∈{x:C|f b x<m x}:=by change f b x<m x;rw[←e];exact ah
  exact (Set.notMem_empty x) (empty ▸ bh)
#print axioms gapHoles_nonempty
#print axioms phys_circle_preconnected
end
end Chapter10.WeakJacobian.Paper.Pert.Bands
