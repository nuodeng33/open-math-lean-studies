import CylinderCaps
namespace Chapter10.WeakJacobian.Paper.Pert.Cylinder
open Set Filter Topology
noncomputable section
variable {ι : Type*}
def liftPart (r:ℝ) (A:ι→Set (C×ℝ)) (n s i:ι) : Set Slice3 :=
  forward r '' A i ∪ {x | (i=n ∧ x=pole r 1) ∨ (i=s ∧ x=pole r (-1))}
theorem liftPart_connected (r:ℝ) (hr:0<r) (A:ι→Set (C×ℝ)) (n s i:ι)
    (hA:IsConnected (A i)) (M:ℝ)
    (hn:∀ p, M<p.2 → p∈A n) (hs:∀ p, M< -p.2→p∈A s) :
    IsConnected (liftPart r A n s i) := by
  have hc := hA.image _ (continuous_forward r).continuousOn
  refine ⟨hc.1.mono (Set.subset_union_left),hc.2.subset_closure Set.subset_union_left ?_⟩
  intro x hx
  rcases hx with hx|hx
  · exact subset_closure hx
  · rcases hx with ⟨eq,e⟩ | ⟨eq,e⟩
    · rw [eq,e]
      exact pole_closure_of_tail r hr 1 (by norm_num) M (A n) (by simpa using hn)
    · rw [eq,e]
      exact pole_closure_of_tail r hr (-1) (by norm_num) M (A s) (by simpa using hs)
theorem forward_inj (r:ℝ) (hr:0<r) : Function.Injective (forward r) := by
  intro p q h
  exact (cylinderHomeomorph r hr).injective (Subtype.ext h)
theorem liftPart_partition (r:ℝ) (hr:0<r) (A:ι→Set (C×ℝ)) (n s:ι)
    (_hns:n≠s) (hdis:Pairwise (Function.onFun Disjoint A)) :
    Pairwise (Function.onFun Disjoint (liftPart r A n s)) := by
  intro i j ne
  apply Set.disjoint_left.mpr
  intro x hi hj
  rcases hi with hi|hi <;> rcases hj with hj|hj
  · obtain ⟨p,hp,rfl⟩:=hi
    obtain ⟨q,hq,e⟩:=hj
    have eq:=forward_inj r hr e
    exact Set.disjoint_left.mp (hdis ne) hp (eq ▸ hq)
  · obtain ⟨p,_,rfl⟩:=hi
    rcases hj with ⟨_,e⟩|⟨_,e⟩
    all_goals exact pole_not_punctured r _ (e ▸ forward_mem r hr p)
  · obtain ⟨p,_,rfl⟩:=hj
    rcases hi with ⟨_,e⟩|⟨_,e⟩
    all_goals exact pole_not_punctured r _ (e ▸ forward_mem r hr p)
  · rcases hi with ⟨e1,e2⟩|⟨e1,e2⟩ <;> rcases hj with ⟨e3,e4⟩|⟨e3,e4⟩
    · exact ne (e1.trans e3.symm)
    · have e := congrFun (e2.symm.trans e4) 0
      simp [pole] at e
      linarith
    · have e := congrFun (e2.symm.trans e4) 0
      simp [pole] at e
      linarith
    · exact ne (e1.trans e3.symm)
theorem liftPart_cover (r:ℝ) (A:ι→Set (C×ℝ)) (n s:ι) :
    ⋃ i,liftPart r A n s i = forward r '' (⋃ i,A i) ∪ {pole r 1,pole r (-1)} := by
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi⟩:=mem_iUnion.mp hx
    rcases hi with ⟨p,hp,rfl⟩ | ⟨_,e⟩ | ⟨_,e⟩
    · exact Or.inl ⟨p,mem_iUnion.mpr ⟨i,hp⟩,rfl⟩
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr e)
  · intro hx
    rcases hx with ⟨p,hp,rfl⟩ | e | e
    · obtain ⟨i,hi⟩:=mem_iUnion.mp hp
      exact mem_iUnion.mpr ⟨i,Or.inl ⟨p,hi,rfl⟩⟩
    · exact mem_iUnion.mpr ⟨n,Or.inr (Or.inl ⟨rfl,e⟩)⟩
    · exact mem_iUnion.mpr ⟨s,Or.inr (Or.inr ⟨rfl,e⟩)⟩
theorem part_open_on_punctured (r:ℝ) (hr:0<r) (A:Set (C×ℝ)) (hA:IsOpen A) :
    IsOpen {x:punctured r | x.val ∈ forward r '' A} := by
  have e : {x:punctured r | x.val ∈ forward r '' A} = (cylinderHomeomorph r hr) '' A := by
    ext x
    constructor
    · rintro ⟨p,hp,eq⟩
      exact ⟨p,hp,Subtype.ext eq⟩
    · rintro ⟨p,hp,rfl⟩
      exact ⟨p,hp,rfl⟩
  rw [e]
  exact (cylinderHomeomorph r hr).isOpenMap _ hA
theorem liftPart_open (r:ℝ) (hr:0<r) (A:ι→Set (C×ℝ)) (n s i:ι)
    (hA:IsOpen (A i)) (M:ℝ)
    (hn:∀ p, M<p.2 → p∈A n) (hs:∀ p, M< -p.2→p∈A s) :
    IsOpen {x:sphere r | x.val ∈ liftPart r A n s i} := by
  have hh:=part_open_on_punctured r hr (A i) hA
  obtain ⟨O,hO,hEq⟩:=isOpen_induced_iff.mp hh
  rw [isOpen_iff_mem_nhds]
  intro x hx
  rcases hx with ⟨p,hp,e⟩ | ⟨ei,ex⟩ | ⟨ei,ex⟩
  · have xP : x.val ∈ punctured r := by rw [←e];exact forward_mem r hr p
    have xx : x.val ∈ O := by
      change (⟨x.val,xP⟩:punctured r) ∈ Subtype.val ⁻¹' O
      rw [hEq]
      exact ⟨p,hp,e⟩
    have cr : Continuous (fun y:sphere r => y.val 1 ^2+y.val 2 ^2) :=
      (((continuous_apply 1).comp continuous_subtypeVal).pow 2).add
        (((continuous_apply 2).comp continuous_subtypeVal).pow 2)
    filter_upwards [(hO.preimage continuous_subtypeVal).mem_nhds xx,
      (isOpen_lt (continuous_const (y:=0)) cr).mem_nhds (show x ∈ {y | 0<y.val 1^2+y.val 2^2} from xP.2)] with y hy hyP
    have yp : y.val ∈ punctured r := ⟨y.property,hyP⟩
    left
    change (⟨y.val,yp⟩:punctured r) ∈ {a:punctured r | a.val ∈ forward r '' A i}
    rw [←hEq]
    exact hy
  · have ev : ∀ᶠ y:sphere r in 𝓝 x, ∀ hy:y.val∈punctured r, M<1*(backward ⟨y.val,hy⟩).2 := by
      have h := tail_near_pole r hr 1 (by norm_num) M
      rw [←ex] at h
      exact (continuous_subtypeVal.continuousAt (x:=x)).eventually h
    have co : Continuous (fun y:sphere r => y.val 0) := (continuous_apply 0).comp continuous_subtypeVal
    have x0 : 0<x.val 0 := by rw [ex];simpa [pole] using hr
    filter_upwards [ev,(isOpen_lt (continuous_const (y:=0)) co).mem_nhds (show x ∈ {y | 0<y.val 0} from x0)] with y ey y0
    have hsplit : y.val ∈ punctured r ∪ {pole r 1,pole r (-1)} :=
      (Set.ext_iff.mp (sphere_split r hr) y.val).mp y.property
    rcases hsplit with hyp|he|he
    · left
      refine ⟨backward (⟨y.val,hyp⟩:punctured r),?_,forward_backward r hr _⟩
      rw [ei]
      exact hn _ (by simpa using ey hyp)
    · exact Or.inr (Or.inl ⟨ei,he⟩)
    · rw [he] at y0
      simp [pole] at y0
      linarith
  · have ev : ∀ᶠ y:sphere r in 𝓝 x, ∀ hy:y.val∈punctured r, M<(-1)*(backward ⟨y.val,hy⟩).2 := by
      have h := tail_near_pole r hr (-1) (by norm_num) M
      rw [←ex] at h
      exact (continuous_subtypeVal.continuousAt (x:=x)).eventually h
    have co : Continuous (fun y:sphere r => y.val 0) := (continuous_apply 0).comp continuous_subtypeVal
    have x0 : x.val 0<0 := by rw [ex];simpa [pole] using neg_neg_of_pos hr
    filter_upwards [ev,(isOpen_lt co (continuous_const (y:=0))).mem_nhds (show x ∈ {y | y.val 0<0} from x0)] with y ey y0
    have hsplit : y.val ∈ punctured r ∪ {pole r 1,pole r (-1)} :=
      (Set.ext_iff.mp (sphere_split r hr) y.val).mp y.property
    rcases hsplit with hyp|he|he
    · left
      refine ⟨backward (⟨y.val,hyp⟩:punctured r),?_,forward_backward r hr _⟩
      rw [ei]
      exact hs _ (by simpa using ey hyp)
    · rw [he] at y0
      simp [pole] at y0
      linarith
    · exact Or.inr (Or.inr ⟨ei,he⟩)
#print axioms liftPart_open

#print axioms liftPart_connected
#print axioms liftPart_partition
#print axioms liftPart_cover
end
end Chapter10.WeakJacobian.Paper.Pert.Cylinder
