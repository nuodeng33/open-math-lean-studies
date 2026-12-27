module
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Tactic
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.Topology.UnitInterval
public import Mathlib.Data.Matrix.Block

-- Source AxisRankOneTransport
section PhysicalPart1
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Matrix
noncomputable section
variable {ι:Type*} [Fintype ι] [DecidableEq ι]

/-- Explicit local positive-oriented vector transport. This is a rank-one
update, not a chosen moving frame or assumed lifting theorem. -/
def axisRankOneTransport (a b:ι→ℝ) : Matrix ι ι ℝ :=
  1 + vecMulVec (b-a) ((a ⬝ᵥ a)⁻¹ • a)

omit [DecidableEq ι] in
private theorem axis_self_pos (a:ι→ℝ) (ha:a≠0):0<a⬝ᵥa:=by
  have hn:0≤a⬝ᵥa:=Finset.sum_nonneg (fun i _=>mul_self_nonneg (a i))
  exact lt_of_le_of_ne hn (fun he=>ha (dotProduct_self_eq_zero.mp he.symm))

theorem axisRankOneTransport_apply (a b:ι→ℝ) (ha:a≠0):
    axisRankOneTransport a b *ᵥ a=b := by
  have hpos:=axis_self_pos a ha
  have hd:((a⬝ᵥa)⁻¹ • a)⬝ᵥa=1:=by
    rw [smul_dotProduct,smul_eq_mul,inv_mul_cancel₀ hpos.ne']
  rw [axisRankOneTransport,Matrix.add_mulVec,Matrix.one_mulVec,
    Matrix.vecMulVec_mulVec,hd]
  change a+1 • (b-a)=b
  rw [one_smul]
  abel

theorem axisRankOneTransport_det (a b:ι→ℝ) (ha:a≠0):
    (axisRankOneTransport a b).det=(a⬝ᵥb)/(a⬝ᵥa) := by
  have hd:=axis_self_pos a ha
  rw [axisRankOneTransport,Matrix.vecMulVec_eq Unit,
    Matrix.det_one_add_replicateCol_mul_replicateRow,smul_dotProduct,dotProduct_sub,smul_eq_mul]
  field_simp [hd.ne']
  ring

theorem axisRankOneTransport_same (a:ι→ℝ):
    axisRankOneTransport a a=1:=by simp [axisRankOneTransport]

theorem axisRankOneTransport_continuous (a:ι→ℝ):
    Continuous (axisRankOneTransport a) := by
  apply continuous_matrix
  intro i j
  change Continuous (fun b:ι→ℝ=>(1:Matrix ι ι ℝ) i j+
    (b i-a i)*(((a⬝ᵥa)⁻¹ • a) j))
  exact continuous_const.add (((continuous_apply i).sub continuous_const).mul continuous_const)

theorem axisRankOneTransport_det_pos (a b:ι→ℝ) (ha:a≠0) (hab:0<a⬝ᵥb):
    0<(axisRankOneTransport a b).det:=by
  rw [axisRankOneTransport_det a b ha]
  exact div_pos hab (axis_self_pos a ha)

#print axioms axisRankOneTransport_apply
#print axioms axisRankOneTransport_det
#print axioms axisRankOneTransport_continuous
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart1

-- Source AxisIntervalFrameTransport
section PhysicalPart2
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Matrix Metric Topology
noncomputable section
variable {ι:Type*} [Fintype ι] [DecidableEq ι]

/-- A nonvanishing actual axial vector field on a compact interval admits a
continuous positive-determinant moving frame, starting at any specified
positive frame sending the fixed axis e to its initial value. The frame
is formed by explicit local rank-one moves, glued finitely using the
connected interval, and no path-lifting axiom is introduced. -/
theorem axis_interval_positive_frame (v:ℝ→ι→ℝ) (hv:Continuous v)
    {a b:ℝ} (hab:a≤b) (hn:∀ t∈Icc a b,v t≠0)
    (e:ι→ℝ) (A₀:Matrix ι ι ℝ) (hA:0<A₀.det) (hAe:A₀*ᵥe=v a) :
    ∃ A:ℝ→Matrix ι ι ℝ,ContinuousOn A (Icc a b) ∧ A a=A₀ ∧
      ∀ t∈Icc a b,0<(A t).det ∧ A t *ᵥ e=v t := by
  classical
  let J:=Icc a b
  let : PreconnectedSpace J:=isPreconnected_iff_preconnectedSpace.mp (isPreconnected_Icc)
  let P:J→Prop:=fun x=>
    ∃ A:ℝ→Matrix ι ι ℝ,ContinuousOn A (Icc a x.val) ∧ A a=A₀ ∧
      ∀ t∈Icc a x.val,0<(A t).det ∧ A t*ᵥe=v t
  let S:Set J:={x|P x}
  have hDot:Continuous (fun q:ℝ×ℝ=>v q.1 ⬝ᵥ v q.2):=by
    unfold dotProduct
    exact continuous_finsetSum _ (fun i _=>((continuous_apply i).comp (hv.comp continuous_fst)).mul
      ((continuous_apply i).comp (hv.comp continuous_snd)))
  have hpos (q:J):0<v q.val ⬝ᵥ v q.val:=by
    have hnn:0≤v q.val⬝ᵥv q.val:=Finset.sum_nonneg (fun i _=>mul_self_nonneg (v q.val i))
    exact lt_of_le_of_ne hnn (fun he=>hn q.val q.property (dotProduct_self_eq_zero.mp he.symm))
  have hloc (q:J):∃ δ>0,∀ x y:ℝ,dist x q.val<δ→dist y q.val<δ→0<v x ⬝ᵥ v y:=by
    let G:Set (ℝ×ℝ):={q|0<v q.1 ⬝ᵥ v q.2}
    have hGo:IsOpen G:=isOpen_lt continuous_const hDot
    have hqG:(q.val,q.val)∈G:=hpos q
    obtain ⟨δ,hδ,hsub⟩:=Metric.isOpen_iff.mp hGo _ hqG
    refine ⟨δ,hδ,?_⟩
    intro x y hx hy
    have hxy:(x,y)∈ball (q.val,q.val) δ:=by
      rw [mem_ball,Prod.dist_eq,max_lt_iff]
      exact ⟨hx,hy⟩
    have hg:(x,y)∈G:=hsub hxy
    exact hg
  have hstep (q:J):∃ δ>0,∀ x y:J,dist x.val q.val<δ→dist y.val q.val<δ→P x→P y:=by
    obtain ⟨δ,hδ,hsub⟩:=hloc q
    refine ⟨δ,hδ,?_⟩
    intro x y hx hy h
    obtain ⟨A,hAc,hA0,hAout⟩:=h
    by_cases hle:y.val≤x.val
    · exact ⟨A,hAc.mono (Icc_subset_Icc le_rfl hle),hA0,
        fun t ht=>hAout t (Icc_subset_Icc le_rfl hle ht)⟩
    · have hxy:x.val≤y.val:=(lt_of_not_ge hle).le
      let f:ℝ→Matrix ι ι ℝ:=fun t=>axisRankOneTransport (v x.val) (v t)*A x.val
      have hf:Continuous f:=((axisRankOneTransport_continuous (v x.val)).comp hv).matrix_mul continuous_const
      have hmatch:EqOn A f (Icc a x.val∩Icc x.val y.val):=by
        intro t ht
        have he:t=x.val:=le_antisymm ht.1.2 ht.2.1
        subst t
        simp [f,axisRankOneTransport_same]
      let B:ℝ→Matrix ι ι ℝ:=(Icc a x.val).piecewise A f
      have hBA:EqOn B A (Icc a x.val):=fun t ht=>piecewise_eq_of_mem _ _ _ ht
      have hBf:EqOn B f (Icc x.val y.val):=by
        intro t ht
        by_cases hm:t∈Icc a x.val
        · exact (hBA hm).trans (hmatch ⟨hm,ht⟩)
        · exact piecewise_eq_of_notMem _ _ _ hm
      have hUnion:Icc a y.val=Icc a x.val∪Icc x.val y.val:=by
        ext t
        constructor
        · intro ht
          rcases le_total t x.val with he|he
          · exact Or.inl ⟨ht.1,he⟩
          · exact Or.inr ⟨he,ht.2⟩
        · rintro (h|h)
          · exact ⟨h.1,h.2.trans hxy⟩
          · exact ⟨x.property.1.trans h.1,h.2⟩
      have hBc:ContinuousOn B (Icc a y.val):=by
        rw [hUnion]
        exact (hAc.congr hBA).union_of_isClosed (hf.continuousOn.congr hBf) isClosed_Icc isClosed_Icc
      refine ⟨B,hBc, (hBA (show a∈Icc a x.val from ⟨le_rfl,x.property.1⟩)).trans hA0,?_⟩
      intro t ht
      rw [hUnion] at ht
      rcases ht with ht|ht
      · rw [hBA ht]
        exact hAout t ht
      · have hxt:Icc x.val y.val⊆J:=Icc_subset_Icc x.property.1 y.property.2
        have htd:dist t q.val<δ:=by
          rw [Real.dist_eq,abs_lt] at hx hy ⊢
          constructor <;> linarith [ht.1,ht.2]
        have hT:=axisRankOneTransport_det_pos (v x.val) (v t) (hn _ x.property) (hsub _ _ hx htd)
        have hAx:=hAout x.val ⟨x.property.1,le_rfl⟩
        rw [hBf ht]
        change 0<(axisRankOneTransport (v x.val) (v t)*A x.val).det ∧
          (axisRankOneTransport (v x.val) (v t)*A x.val)*ᵥe=v t
        exact ⟨by rw [Matrix.det_mul];exact mul_pos hT hAx.1,
          by rw [←Matrix.mulVec_mulVec,hAx.2,axisRankOneTransport_apply _ _ (hn _ x.property)]⟩
  have hOpen:IsOpen S:=by
    apply isOpen_iff_mem_nhds.mpr
    intro q hq
    obtain ⟨δ,hδ,hδall⟩:=hstep q
    exact Filter.mem_of_superset (Metric.ball_mem_nhds q hδ)
      (fun y hy=>hδall q y (by simp [hδ]) (Metric.mem_ball.mp hy) hq)
  have hClosed:IsOpen Sᶜ:=by
    apply isOpen_iff_mem_nhds.mpr
    intro q hq
    obtain ⟨δ,hδ,hδall⟩:=hstep q
    exact Filter.mem_of_superset (Metric.ball_mem_nhds q hδ)
      (fun y hy hyS=>hq (hδall y q (Metric.mem_ball.mp hy) (by simp [hδ]) hyS))
  have hC:IsClopen S:=⟨isOpen_compl_iff.mp hClosed,hOpen⟩
  let qa:J:=⟨a,⟨le_rfl,hab⟩⟩
  let qb:J:=⟨b,⟨hab,le_rfl⟩⟩
  have hqa:qa∈S:=by
    refine ⟨fun _=>A₀,continuous_const.continuousOn,rfl,?_⟩
    intro t ht
    have he:t=a:=le_antisymm ht.2 ht.1
    rw [he]
    exact ⟨hA,hAe⟩
  rcases isClopen_iff.mp hC with hs|hs
  · rw [hs] at hqa;exact hqa.elim
  · have hqb:qb∈S:=hs.symm ▸ mem_univ _
    exact hqb

#print axioms axis_interval_positive_frame
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart2

-- Source PositiveDeterminantMatrixPath
section PhysicalPart3
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Matrix Set
noncomputable section

/-- Elementary transvections yield actual continuous determinant-one paths.
No GL connectivity theorem is postulated. -/
private theorem diag2n_transvections {ι:Type*} [Fintype ι] [DecidableEq ι]
    {i j:ι} (hij:i≠j) (a:ℝ) (ha:a≠0) :
    Matrix.SpecialLinearGroup.diag2n hij a ha =
      Matrix.SpecialLinearGroup.transvection hij a *
      Matrix.SpecialLinearGroup.transvection hij.symm (-a⁻¹) *
      Matrix.SpecialLinearGroup.transvection hij a *
      Matrix.SpecialLinearGroup.transvection hij (-1) *
      Matrix.SpecialLinearGroup.transvection hij.symm 1 *
      Matrix.SpecialLinearGroup.transvection hij (-1) := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.diag2n_coe]
  change diagonal (fun k=> if k=i then a else if k=j then a⁻¹ else 1) =
    Matrix.transvection i j a * Matrix.transvection j i (-a⁻¹) *
    Matrix.transvection i j a * Matrix.transvection i j (-1) *
    Matrix.transvection j i 1 * Matrix.transvection i j (-1)
  simp only [mul_assoc]
  have hij' : j≠i:=Ne.symm hij
  ext k l
  by_cases hk:k=i
  · subst k
    by_cases hl:l=i
    · subst l
      simp (disch := assumption) only [Matrix.transvection_mul_apply_same,Matrix.transvection_mul_apply_of_ne]
      simp_all [Matrix.transvection]
    · by_cases hj:l=j
      · subst l
        simp (disch := assumption) only [Matrix.transvection_mul_apply_same,Matrix.transvection_mul_apply_of_ne]
        simp_all [Matrix.transvection]
      · have hl':i≠l:=Ne.symm hl
        have hj':j≠l:=Ne.symm hj
        simp (disch := assumption) only [Matrix.transvection_mul_apply_same,Matrix.transvection_mul_apply_of_ne]
        simp_all [Matrix.transvection]
  · by_cases hk':k=j
    · subst k
      by_cases hl:l=i
      · subst l
        simp (disch := assumption) only [Matrix.transvection_mul_apply_same,Matrix.transvection_mul_apply_of_ne]
        simp_all [Matrix.transvection]
      · by_cases hj:l=j
        · subst l
          simp (disch := assumption) only [Matrix.transvection_mul_apply_same,Matrix.transvection_mul_apply_of_ne]
          simp_all [Matrix.transvection]
        · have hl':i≠l:=Ne.symm hl
          have hj':j≠l:=Ne.symm hj
          simp (disch := assumption) only [Matrix.transvection_mul_apply_same,Matrix.transvection_mul_apply_of_ne]
          simp_all [Matrix.transvection]
    · have hi:i≠k:=Ne.symm hk
      have hj:j≠k:=Ne.symm hk'
      simp (disch := assumption) only [Matrix.transvection_mul_apply_of_ne]
      simp_all [Matrix.transvection,Matrix.one_apply,Matrix.diagonal_apply]
      by_cases hkl:k=l
      · subst l; simp [hk,hk']
      · simp [hkl]

theorem determinant_one_matrix_path {ι:Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    (M:Matrix ι ι ℝ) (hM:M.det=1) :
    ∃ g:ℝ→Matrix ι ι ℝ, Continuous g ∧ g 0=1 ∧ g 1=M ∧ ∀ t,(g t).det=1 := by
  let P:Matrix.SpecialLinearGroup ι ℝ→Prop:=fun A=>
    ∃ g:ℝ→Matrix ι ι ℝ,Continuous g ∧ g 0=1 ∧ g 1=A.val ∧ ∀ t,(g t).det=1
  have ht (i j:ι) (hij:i≠j) (a:ℝ) : P (Matrix.SpecialLinearGroup.transvection hij a):=by
    let g:ℝ→Matrix ι ι ℝ:=fun t=>Matrix.transvection i j (t*a)
    have hg:Continuous g:=by
      apply continuous_matrix
      intro k l
      simp only [g,Matrix.transvection,Matrix.add_apply,Matrix.single_apply]
      by_cases he:i=k ∧ j=l
      · simp only [he]
        exact continuous_const.add (continuous_id.mul continuous_const)
      · simp only [he]
        exact continuous_const.add continuous_const
    exact ⟨g,hg,by simp [g],by simp [g,Matrix.SpecialLinearGroup.transvection],fun t=>det_transvection_of_ne i j hij _⟩
  have hm (A B:Matrix.SpecialLinearGroup ι ℝ) (ha:P A) (hb:P B):P (A*B):=by
    obtain ⟨g,hg,hg0,hg1,hgd⟩:=ha
    obtain ⟨k,hk,hk0,hk1,hkd⟩:=hb
    exact ⟨fun t=>g t*k t,hg.matrix_mul hk,by change g 0*k 0=1; rw [hg0,hk0,mul_one],
      by change g 1*k 1=A.val*B.val; rw [hg1,hk1],fun t=>by change (g t*k t).det=1; rw [Matrix.det_mul,hgd,hkd,mul_one]⟩
  have hd (i j:ι) (hij:i≠j) (a:ℝ) (ha:a≠0):P (Matrix.SpecialLinearGroup.diag2n hij a ha):=by
    rw [diag2n_transvections hij a ha]
    refine hm _ _ (hm _ _ (hm _ _ (hm _ _ (hm _ _ ?_ ?_) ?_) ?_) ?_) ?_
    all_goals exact ht _ _ _ _
  exact Matrix.SpecialLinearGroup.diagonal_transvection_induction' P ⟨M,hM⟩
    (fun i j hij {a} ha=>hd i j hij a ha) ht hm

#print axioms determinant_one_matrix_path
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart3

-- Source PositiveGLPath
section PhysicalPart4
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Matrix Set
noncomputable section
variable {ι:Type*} [Fintype ι] [DecidableEq ι]

private def oneRowScale (i:ι) (r:ℝ) : Matrix ι ι ℝ :=
  diagonal (fun j=>if j=i then r else 1)

private theorem oneRowScale_det (i:ι) (r:ℝ) : (oneRowScale i r).det=r:=by
  rw [oneRowScale,Matrix.det_diagonal]
  simp

omit [Fintype ι] in
private theorem oneRowScale_one (i:ι) : oneRowScale i 1=1:=by
  unfold oneRowScale
  simp

private theorem oneRowScale_inv_mul (i:ι) {r:ℝ} (hr:r≠0):
    oneRowScale i r * oneRowScale i r⁻¹=1:=by
  rw [oneRowScale,oneRowScale,Matrix.diagonal_mul_diagonal]
  ext j k
  by_cases hj:j=i <;> by_cases hk:k=i <;>
    simp_all [Matrix.diagonal_apply,Matrix.one_apply]

/-- The positive determinant component has an explicit path from identity
to each given real matrix. Scaling one actual row reduces to the verified
elementary determinant-one path. -/
theorem positive_determinant_matrix_path [Nontrivial ι] (i:ι) (M:Matrix ι ι ℝ) (hM:0<M.det):
    ∃ g:ℝ→Matrix ι ι ℝ,Continuous g ∧ g 0=1 ∧ g 1=M ∧
      ∀ t∈Icc (0:ℝ) 1,0<(g t).det := by
  let d:=M.det
  have hd:0<d:=hM
  let A:=oneRowScale i d⁻¹*M
  have hdA:A.det=1:=by
    rw [show A=oneRowScale i d⁻¹*M from rfl,Matrix.det_mul,oneRowScale_det]
    exact inv_mul_cancel₀ hd.ne'
  obtain ⟨g,hg,hg0,hg1,hgd⟩:=determinant_one_matrix_path A hdA
  let D:ℝ→Matrix ι ι ℝ:=fun t=>oneRowScale i (1-t+t*d)
  have hD:Continuous D:=by
    apply continuous_matrix
    intro j k
    by_cases hj:j=k
    · subst k
      by_cases hi:j=i
      · subst j
        have hc:Continuous (fun t:ℝ=>1-t+t*d):=by fun_prop
        simpa [D,oneRowScale] using hc
      · simpa [D,oneRowScale,hi] using (continuous_const:Continuous (fun _:ℝ=>(1:ℝ)))
    · simpa [D,oneRowScale,Matrix.diagonal_apply,hj] using
        (continuous_const:Continuous (fun _:ℝ=>(0:ℝ)))
  refine ⟨fun t=>D t*g t,hD.matrix_mul hg,?_,?_,?_⟩
  · change D 0*g 0=1
    rw [hg0,mul_one]
    simp [D,oneRowScale_one]
  · change D 1*g 1=M
    rw [hg1]
    change oneRowScale i (1-1+1*d)*(oneRowScale i d⁻¹*M)=M
    rw [sub_self,one_mul,zero_add,←mul_assoc,oneRowScale_inv_mul i hd.ne',one_mul]
  · intro t ht
    change 0<(D t*g t).det
    rw [Matrix.det_mul,hgd,mul_one,show D t=oneRowScale i (1-t+t*d) from rfl,oneRowScale_det]
    by_cases hz:t=0
    · simp [hz]
    · have hp:0<t:=lt_of_le_of_ne ht.1 (Ne.symm hz)
      exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr ht.2) (mul_pos hp hd)

#print axioms positive_determinant_matrix_path
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart4

-- Source PositiveAxisStabilizerPath
section PhysicalPart5
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Matrix
noncomputable section
variable {ι:Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]

/-- Positive determinant frames fixing the oriented first axis have an
explicit path fixing that axis at every stage. The transverse block uses
the independently verified actual GL-positive path; the shear is linear. -/
theorem positive_axis_stabilizer_path (i₀:ι) (M:Matrix (Unit⊕ι) (Unit⊕ι) ℝ)
    (hM:0<M.det) (haxis:M*ᵥPi.single (Sum.inl ()) 1=Pi.single (Sum.inl ()) 1):
    ∃ A:ℝ→Matrix (Unit⊕ι) (Unit⊕ι) ℝ,Continuous A ∧ A 0=1 ∧ A 1=M ∧
      ∀ t∈Icc (0:ℝ) 1,0<(A t).det ∧
        A t*ᵥPi.single (Sum.inl ()) 1=Pi.single (Sum.inl ()) 1 := by
  have hcol (j:Unit⊕ι):M j (Sum.inl ())=(Pi.single (Sum.inl ()) (1:ℝ):Unit⊕ι→ℝ) j:=by
    have he:=congrFun haxis j
    rw [Matrix.mulVec_single_one] at he
    exact he
  let B:=M.toBlocks₁₂
  let D:=M.toBlocks₂₂
  have h11:M.toBlocks₁₁=1:=by
    ext i j
    cases i;cases j
    change M (Sum.inl ()) (Sum.inl ())=1
    simpa using hcol (Sum.inl ())
  have h21:M.toBlocks₂₁=0:=by
    ext i j
    cases j
    change M (Sum.inr i) (Sum.inl ())=0
    simpa using hcol (Sum.inr i)
  have hrep:M=fromBlocks (1:Matrix Unit Unit ℝ) B 0 D:=by
    rw [←fromBlocks_toBlocks M,h11,h21]
  have hD:0<D.det:=by rw [hrep,det_fromBlocks_zero₂₁,det_one,one_mul] at hM;exact hM
  obtain ⟨g,hg,hg0,hg1,hgd⟩:=positive_determinant_matrix_path i₀ D hD
  let A:ℝ→Matrix (Unit⊕ι) (Unit⊕ι) ℝ:=fun t=>fromBlocks 1 (t • B) 0 (g t)
  have hAc:Continuous A:=by
    apply continuous_matrix
    intro i j
    rcases i with i|i <;> rcases j with j|j
    · exact continuous_const
    · change Continuous (fun t:ℝ=>t*B i j)
      exact continuous_id.mul continuous_const
    · exact continuous_const
    · change Continuous (fun t:ℝ=>g t i j)
      exact (continuous_apply j).comp ((continuous_apply i).comp hg)
  refine ⟨A,hAc,?_,?_,?_⟩
  · change fromBlocks 1 ((0:ℝ) • B) 0 (g 0)=1
    rw [zero_smul,hg0,fromBlocks_one]
  · change fromBlocks 1 ((1:ℝ) • B) 0 (g 1)=M
    rw [one_smul,hg1,←hrep]
  · intro t ht
    refine ⟨?_,?_⟩
    · change 0<(fromBlocks (1:Matrix Unit Unit ℝ) (t • B) 0 (g t)).det
      rw [det_fromBlocks_zero₂₁,det_one,one_mul]
      exact hgd t ht
    · rw [Matrix.mulVec_single_one]
      funext j
      cases j with
      | inl i=>cases i; simp [A,Matrix.fromBlocks]
      | inr i=>simp [A,Matrix.fromBlocks]

#print axioms positive_axis_stabilizer_path
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart5

-- Source AxisIntervalMatchedFrames
section PhysicalPart6
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Matrix Topology
noncomputable section
variable {ι:Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]

/-- The axial moving frame can match both specified endpoint frames,
provided their determinants have the chosen positive orientation and
both carry the same first vector to the true axial section direction. -/
theorem axis_interval_matched_frames (i₀:ι)
    (v:ℝ→Unit⊕ι→ℝ) (hv:Continuous v)
    {a b:ℝ} (hab:a<b) (hn:∀ t∈Icc a b,v t≠0)
    (A₀ A₁:Matrix (Unit⊕ι) (Unit⊕ι) ℝ)
    (hA₀:0<A₀.det) (hA₁:0<A₁.det)
    (hAe₀:A₀*ᵥPi.single (Sum.inl ()) 1=v a)
    (hAe₁:A₁*ᵥPi.single (Sum.inl ()) 1=v b):
    ∃ A:ℝ→Matrix (Unit⊕ι) (Unit⊕ι) ℝ,ContinuousOn A (Icc a b) ∧
      A a=A₀ ∧ A b=A₁ ∧ ∀ t∈Icc a b,0<(A t).det ∧
        A t*ᵥPi.single (Sum.inl ()) 1=v t := by
  let e:Unit⊕ι→ℝ:=Pi.single (Sum.inl ()) 1
  obtain ⟨B,hBc,hB₀,hB⟩:=axis_interval_positive_frame v hv hab.le hn e A₀ hA₀ hAe₀
  have hb:=hB b ⟨hab.le,le_rfl⟩
  let C:Matrix (Unit⊕ι) (Unit⊕ι) ℝ:=(B b)⁻¹*A₁
  have hU:IsUnit (B b).det:=isUnit_iff_ne_zero.mpr hb.1.ne'
  have hBinv:0<((B b)⁻¹).det:=by
    have he:=Matrix.det_nonsing_inv_mul_det (B b) hU
    by_contra! hn
    have h:=mul_nonpos_of_nonpos_of_nonneg hn hb.1.le
    linarith
  have hC:0<C.det:=by
    change 0<((B b)⁻¹*A₁).det
    rw [Matrix.det_mul];exact mul_pos hBinv hA₁
  have hCe:C*ᵥe=e:=by
    change ((B b)⁻¹*A₁)*ᵥe=e
    rw [←Matrix.mulVec_mulVec,hAe₁,←hb.2,Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ hU,Matrix.one_mulVec]
  obtain ⟨g,hg,hg0,hg1,hgp⟩:=positive_axis_stabilizer_path i₀ C hC hCe
  let A:ℝ→Matrix (Unit⊕ι) (Unit⊕ι) ℝ:=fun t=>B t*g ((t-a)/(b-a))
  have hpar:Continuous (fun t:ℝ=>(t-a)/(b-a)):=by fun_prop
  have hmul:Continuous (fun q:Matrix (Unit⊕ι) (Unit⊕ι) ℝ×Matrix (Unit⊕ι) (Unit⊕ι) ℝ=>q.1*q.2):=
    continuous_fst.matrix_mul continuous_snd
  have hc:ContinuousOn (fun t=>g ((t-a)/(b-a))) (Icc a b):=(hg.comp hpar).continuousOn
  have hAc:ContinuousOn A (Icc a b):=hmul.comp_continuousOn (hBc.prodMk hc)
  refine ⟨A,hAc,?_,?_,?_⟩
  · change B a*g ((a-a)/(b-a))=A₀
    rw [sub_self,zero_div,hg0,mul_one,hB₀]
  · change B b*g ((b-a)/(b-a))=A₁
    rw [div_self (sub_ne_zero.mpr hab.ne'),hg1]
    change B b*((B b)⁻¹*A₁)=A₁
    rw [←mul_assoc,Matrix.mul_nonsing_inv _ hU,one_mul]
  · intro t ht
    have hparMem:(t-a)/(b-a)∈Icc (0:ℝ) 1:=
      ⟨div_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr hab.le),
        (div_le_iff₀ (sub_pos.mpr hab)).mpr (by linarith [ht.2])⟩
    have hh:=hgp _ hparMem
    have hBt:=hB t ht
    exact ⟨by change 0<(B t*g ((t-a)/(b-a))).det;rw [Matrix.det_mul];exact mul_pos hBt.1 hh.1,
      by change (B t*g ((t-a)/(b-a)))*ᵥe=v t
         rw [←Matrix.mulVec_mulVec,hh.2,hBt.2]⟩

#print axioms axis_interval_matched_frames
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart6

-- Source AxisFrameWithGermBands
section PhysicalPart7
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Matrix Topology
noncomputable section
variable {ι:Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]

private def clampReal (a b t:ℝ):ℝ:=max a (min b t)
private theorem clampReal_cont (a b:ℝ):Continuous (clampReal a b):=
  continuous_const.max (continuous_const.min continuous_id)
private theorem clampReal_mem {a b:ℝ} (h:a≤b) (t:ℝ):clampReal a b t∈Icc a b:=
  ⟨le_max_left _ _,max_le h (min_le_left _ _)⟩
private theorem clampReal_low {a b t:ℝ} (h:t≤a):clampReal a b t=a:=max_eq_left ((min_le_right _ _).trans h)
private theorem clampReal_high {a b t:ℝ} (h:a≤b) (ht:b≤t):clampReal a b t=b:=by
  unfold clampReal;rw [min_eq_left ht,max_eq_right h]
private theorem clampReal_mid {a b t:ℝ} (ht:t∈Icc a b):clampReal a b t=t:=by
  unfold clampReal;rw [min_eq_right ht.2,max_eq_right ht.1]

/-- Assemble three explicitly matched positive frames and two constant
germ bands into one globally continuous frame. Clamping each interval
and composing with fixed inverse corrections makes the interfaces exact
without any piecewise topology assumptions. -/
theorem axis_frame_with_germ_bands (i₀:ι) (v:ℝ→Unit⊕ι→ℝ) (hv:Continuous v)
    {η:ℝ} (hη:0<η) (hη1:η<1)
    (hn:∀ t∈Icc (-2:ℝ) 2,v t≠0)
    (L R:Matrix (Unit⊕ι) (Unit⊕ι) ℝ)
    (hL:0<L.det) (hR:0<R.det)
    (hl:∀ t:ℝ,|t+1|≤η→v t=L*ᵥPi.single (Sum.inl ()) 1)
    (hr:∀ t:ℝ,|t-1|≤η→v t=R*ᵥPi.single (Sum.inl ()) 1):
    ∃ A:ℝ→Matrix (Unit⊕ι) (Unit⊕ι) ℝ,Continuous A ∧
      (∀ t:ℝ,0<(A t).det) ∧
      (∀ t∈Icc (-2:ℝ) 2,A t*ᵥPi.single (Sum.inl ()) 1=v t) ∧
      (∀ t:ℝ,|t+1|≤η/2→A t=L) ∧
      (∀ t:ℝ,|t-1|≤η/2→A t=R) := by
  let a:ℝ:= -1-η/2
  let b:ℝ:= -1+η/2
  let c:ℝ:=1-η/2
  let d:ℝ:=1+η/2
  have ha:(-2:ℝ)<a:=by dsimp [a];linarith
  have hab:a<b:=by dsimp [a,b];linarith
  have hbc:b<c:=by dsimp [b,c];linarith
  have hcd:c<d:=by dsimp [c,d];linarith
  have hd:d<2:=by dsimp [d];linarith
  let e:Unit⊕ι→ℝ:=Pi.single (Sum.inl ()) 1
  have haL:L*ᵥe=v a:=(hl _ (by dsimp [a];rw [abs_le];constructor <;> linarith)).symm
  have hbL:L*ᵥe=v b:=(hl _ (by dsimp [b];rw [abs_le];constructor <;> linarith)).symm
  have hcR:R*ᵥe=v c:=(hr _ (by dsimp [c];rw [abs_le];constructor <;> linarith)).symm
  have hdR:R*ᵥe=v d:=(hr _ (by dsimp [d];rw [abs_le];constructor <;> linarith)).symm
  obtain ⟨F,hF,hF0,hFo⟩:=axis_interval_positive_frame (fun t=>v (-t))
    (hv.comp continuous_neg) (a:= -a) (b:=2) (by linarith)
    (fun t ht=>hn _ ⟨by linarith [ht.2],by linarith [ht.1,ha,hab,hbc,hcd,hd]⟩)
    e L hL (by simpa only [neg_neg] using haL)
  obtain ⟨G,hG,hG0,hG1,hGo⟩:=axis_interval_matched_frames i₀ v hv hbc
    (fun t ht=>hn t ⟨ha.le.trans (hab.le.trans ht.1),ht.2.trans (hcd.le.trans hd.le)⟩)
    L R hL hR hbL hcR
  obtain ⟨K,hK,hK0,hKo⟩:=axis_interval_positive_frame v hv (a:=d) (b:=2) hd.le
    (fun t ht=>hn t ⟨ha.le.trans (hab.le.trans (hbc.le.trans (hcd.le.trans ht.1))),ht.2⟩)
    e R hR hdR
  let F' : ℝ→Matrix (Unit⊕ι) (Unit⊕ι) ℝ:=fun t=>F (clampReal (-a) 2 (-t))
  let G' : ℝ→Matrix (Unit⊕ι) (Unit⊕ι) ℝ:=fun t=>G (clampReal b c t)
  let K' : ℝ→Matrix (Unit⊕ι) (Unit⊕ι) ℝ:=fun t=>K (clampReal d 2 t)
  have hF' : Continuous F':=hF.comp_continuous ((clampReal_cont (-a) 2).comp continuous_neg)
    (fun _=>clampReal_mem (by linarith : -a≤2) _)
  have hG' : Continuous G':=hG.comp_continuous (clampReal_cont b c) (fun _=>clampReal_mem hbc.le _)
  have hK' : Continuous K':=hK.comp_continuous (clampReal_cont d 2) (fun _=>clampReal_mem hd.le _)
  have hLU:IsUnit L.det:=isUnit_iff_ne_zero.mpr hL.ne'
  have hRU:IsUnit R.det:=isUnit_iff_ne_zero.mpr hR.ne'
  have hLi:0<L⁻¹.det:=by
    have he:=Matrix.det_nonsing_inv_mul_det L hLU
    by_contra! hn;have hh:=mul_nonpos_of_nonpos_of_nonneg hn hL.le;linarith
  have hRi:0<R⁻¹.det:=by
    have he:=Matrix.det_nonsing_inv_mul_det R hRU
    by_contra! hn;have hh:=mul_nonpos_of_nonpos_of_nonneg hn hR.le;linarith
  let A:ℝ→Matrix (Unit⊕ι) (Unit⊕ι) ℝ:=fun t=>F' t*L⁻¹*G' t*R⁻¹*K' t
  have hA:Continuous A:=(((hF'.matrix_mul continuous_const).matrix_mul hG').matrix_mul continuous_const).matrix_mul hK'
  have hAp (t:ℝ):0<(A t).det:=by
    change 0<(F' t*L⁻¹*G' t*R⁻¹*K' t).det
    simp only [Matrix.det_mul]
    exact mul_pos (mul_pos (mul_pos (mul_pos
      (hFo _ (clampReal_mem (by linarith : -a≤2) _)).1 hLi)
      (hGo _ (clampReal_mem hbc.le _)).1) hRi) (hKo _ (clampReal_mem hd.le _)).1
  have hFlo (t:ℝ) (ht:a≤t):F' t=L:=by
    change F (clampReal (-a) 2 (-t))=L
    rw [clampReal_low (by linarith : -t≤ -a),hF0]
  have hGlo (t:ℝ) (ht:t≤b):G' t=L:=by unfold G';rw [clampReal_low ht,hG0]
  have hGhi (t:ℝ) (ht:c≤t):G' t=R:=by unfold G';rw [clampReal_high hbc.le ht,hG1]
  have hKlo (t:ℝ) (ht:t≤d):K' t=R:=by unfold K';rw [clampReal_low ht,hK0]
  have hAl (t:ℝ) (ht:t≤b):A t=F' t:=by
    change F' t*L⁻¹*G' t*R⁻¹*K' t=F' t
    rw [hGlo t ht,hKlo t (ht.trans (hbc.le.trans hcd.le)),
      Matrix.mul_assoc (F' t) L⁻¹ L,Matrix.nonsing_inv_mul _ hLU,mul_one,
      Matrix.mul_assoc (F' t) R⁻¹ R,Matrix.nonsing_inv_mul _ hRU,mul_one]
  have hAm (t:ℝ) (ht1:a≤t) (ht2:t≤d):A t=G' t:=by
    change F' t*L⁻¹*G' t*R⁻¹*K' t=G' t
    rw [hFlo t ht1,hKlo t ht2,Matrix.mul_nonsing_inv _ hLU,one_mul,
      Matrix.mul_assoc (G' t) R⁻¹ R,Matrix.nonsing_inv_mul _ hRU,mul_one]
  have hAr (t:ℝ) (ht:c≤t):A t=K' t:=by
    change F' t*L⁻¹*G' t*R⁻¹*K' t=K' t
    rw [hFlo t (hab.le.trans (hbc.le.trans ht)),hGhi t ht,
      Matrix.mul_nonsing_inv _ hLU,one_mul,Matrix.mul_nonsing_inv _ hRU,one_mul]
  refine ⟨A,hA,hAp,?_,?_,?_⟩
  · intro t ht
    rcases le_total t a with hta|hat
    · rw [hAl t (hta.trans hab.le)]
      change F (clampReal (-a) 2 (-t))*ᵥe=v t
      have he:-t∈Icc (-a) 2:=⟨by linarith,by linarith [ht.1]⟩
      rw [clampReal_mid he]
      simpa only [neg_neg] using (hFo _ he).2
    · rcases le_total t b with htb|hbt
      · rw [hAl t htb,hFlo t hat]
        exact (hl _ (by rw [abs_le];dsimp [a,b] at hat htb;constructor <;> linarith)).symm
      · rcases le_total t c with htc|hct
        · rw [hAm t hat (htc.trans hcd.le)]
          change G (clampReal b c t)*ᵥe=v t
          rw [clampReal_mid ⟨hbt,htc⟩]
          exact (hGo t ⟨hbt,htc⟩).2
        · rcases le_total t d with htd|hdt
          · rw [hAr t hct,hKlo t htd]
            exact (hr _ (by rw [abs_le];dsimp [c,d] at hct htd;constructor <;> linarith)).symm
          · rw [hAr t hct]
            change K (clampReal d 2 t)*ᵥe=v t
            rw [clampReal_mid ⟨hdt,ht.2⟩]
            exact (hKo _ ⟨hdt,ht.2⟩).2
  · intro t ht
    have haband:=abs_le.mp ht
    have h1:a≤t:=by dsimp [a];linarith [haband.1]
    have h2:t≤b:=by dsimp [b];linarith [haband.2]
    rw [hAl t h2,hFlo t h1]
  · intro t ht
    have haband:=abs_le.mp ht
    have h1:c≤t:=by dsimp [c];linarith [haband.1]
    have h2:t≤d:=by dsimp [d];linarith [haband.2]
    rw [hAr t h1,hKlo t h2]

#print axioms axis_frame_with_germ_bands
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart7
