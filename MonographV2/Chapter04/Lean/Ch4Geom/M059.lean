module
public import DropUnion.CollarAndSurgery25
public import Mathlib.Topology.MetricSpace.Thickening
public import Ch4Geom.M057
public import Ch4Geom.M058
public import Mathlib.LinearAlgebra.Determinant

-- Source ThinNormalizedDipoleHomotopy
section PhysicalPart1
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Metric Topology
noncomputable section
abbrev ActualDipoleCoords:=ℝ×(Fin 24→ℝ)

def thinDipoleRead (f:ActualDipoleCoords→ActualDipoleCoords) (d:ℝ) (z:ActualDipoleCoords) :
    ActualDipoleCoords :=
  ((f (z.1,d • z.2)).1,d⁻¹ • (f (z.1,d • z.2)).2)

/-- The boundary homotopy needed by the original dipole surgery follows
constructively from an aligned section: on the axis it has the sign of
t²−1 away from the two germs, and at the germs the transverse coordinates
are exactly the actual normal coordinates. Compactness gives one common
thin width; no degree/homology or boundary homotopy is postulated. -/
theorem thin_normalized_dipole_homotopy
    (f:ActualDipoleCoords→ActualDipoleCoords) (hf:Continuous f)
    {η ε:ℝ} (_hη:0<η) (hη1:η<1) (hε:0<ε)
    (haxis:∀ t:ℝ, |t|≤2→ η≤|t-1|→η≤|t+1|→
      0<(t^2-1)*(f (t,0)).1)
    (hgerm:∀ t:ℝ,∀ y:Fin 24→ℝ,
      (|t-1|≤η∨|t+1|≤η)→‖y‖≤ε→(f (t,y)).2=y) :
    ∃ d:ℝ,0<d ∧ d≤ε ∧ d≤1 ∧
      ∃ H:ℝ×ActualDipoleCoords→ActualDipoleCoords,Continuous H ∧
        (∀ a∈Icc (0:ℝ) 1,∀ z∈TubeFullBdry,H (a,z)≠0) ∧
        (∀ z,H (0,z)=modelDipole25 z) ∧
        (∀ z,H (1,z)=thinDipoleRead f d z) := by
  let T:Set ℝ:={t | |t|≤2 ∧ η≤|t-1| ∧ η≤|t+1|}
  have hTc:IsCompact T:=by
    have hclosed:IsClosed T:=(isClosed_le continuous_abs continuous_const).inter
      ((isClosed_le continuous_const (continuous_abs.comp (continuous_id.sub continuous_const))).inter
        (isClosed_le continuous_const (continuous_abs.comp (continuous_id.add continuous_const))))
    have hc:IsCompact (Icc (-2:ℝ) 2):=isCompact_Icc
    exact hc.of_isClosed_subset hclosed (fun t ht=>abs_le.mp ht.1)
  let A:Set ActualDipoleCoords:=(fun t:ℝ=>(t,0)) '' T
  have hAc:IsCompact A:=hTc.image (continuous_id.prodMk continuous_const)
  let G:Set ActualDipoleCoords:={z|0<(z.1^2-1)*(f z).1}
  have hGo:IsOpen G:=isOpen_lt continuous_const
    (((continuous_fst.pow 2).sub continuous_const).mul (continuous_fst.comp hf))
  have hAG:A⊆G:=by
    rintro z ⟨t,ht,rfl⟩
    exact haxis t ht.1 ht.2.1 ht.2.2
  obtain ⟨δ,hδ,hGO⟩:=hAc.exists_thickening_subset_open hGo hAG
  let d:=min ε (min 1 (δ/2))
  have hd:0<d:=lt_min hε (lt_min (by norm_num) (by positivity))
  have hdε:d≤ε:=min_le_left _ _
  have hd1:d≤1:=(min_le_right _ _).trans (min_le_left _ _)
  have hdδ:d<δ:=((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by linarith)
  let g:=thinDipoleRead f d
  have hg:Continuous g:=by
    have hdsm:Continuous (fun z:ActualDipoleCoords=>d • z.2):=by fun_prop
    have hc:Continuous (fun z:ActualDipoleCoords=>(z.1,d • z.2)):=continuous_fst.prodMk hdsm
    have hfc:Continuous (fun z:ActualDipoleCoords=>f (z.1,d • z.2)):=hf.comp hc
    have hs:Continuous (fun z:ActualDipoleCoords=>d⁻¹ • (f (z.1,d • z.2)).2):=
      (continuous_snd.comp hfc).const_smul d⁻¹
    exact (continuous_fst.comp hfc).prodMk hs
  have hm:Continuous modelDipole25:=
    ((continuous_fst.pow 2).sub continuous_const).prodMk continuous_snd
  let H:ℝ×ActualDipoleCoords→ActualDipoleCoords:=fun q=>
    (1-q.1) • modelDipole25 q.2+q.1 • g q.2
  have hH:Continuous H:=((continuous_const.sub continuous_fst).smul (hm.comp continuous_snd)).add
    (continuous_fst.smul (hg.comp continuous_snd))
  refine ⟨d,hd,hdε,hd1,H,hH,?_,?_,?_⟩
  · intro a ha z hz
    have hnorm:‖z.2‖≤1:= (pi_norm_le_iff_of_nonneg (by norm_num)).mpr (fun i=>by
      rw [Real.norm_eq_abs]; exact (abs_le_supNorm24 z.2 i).trans hz.1.2)
    have hsmall:‖d • z.2‖≤d:=by rw [norm_smul,Real.norm_eq_abs,abs_of_pos hd]; exact mul_le_of_le_one_right hd.le hnorm
    by_cases hnear:|z.1-1|≤η∨|z.1+1|≤η
    · have ht:|z.1|≠2:=by
        intro he
        rw [abs_eq (by norm_num : (0:ℝ)≤2)] at he
        rcases he with he|he <;> rw [he] at hnear <;> norm_num at hnear <;> rcases hnear with h|h <;> linarith
      have hsup:supNorm24 z.2=1:=hz.2.resolve_left ht
      have hz2:z.2≠0:=by
        intro hzero
        have hzsup: supNorm24 z.2=0:=(supNorm24_eq_zero_iff z.2).mpr hzero
        linarith
      have hsnd:(g z).2=z.2:=by
        change d⁻¹ • (f (z.1,d • z.2)).2=z.2
        rw [hgerm _ _ hnear (hsmall.trans hdε),smul_smul,inv_mul_cancel₀ hd.ne',one_smul]
      intro hzero
      have he:=congrArg Prod.snd hzero
      change (1-a) • z.2+a • (g z).2=0 at he
      rw [hsnd,←add_smul,sub_add_cancel,one_smul] at he
      exact hz2 he
    · have hnear':η < |z.1-1| ∧ η < |z.1+1|:=by
        constructor
        · by_contra! hh;exact hnear (Or.inl hh)
        · by_contra! hh;exact hnear (Or.inr hh)
      have hzT:z.1∈T:=⟨hz.1.1,hnear'.1.le,hnear'.2.le⟩
      have hza:(z.1,(0:Fin 24→ℝ))∈A:=⟨z.1,hzT,rfl⟩
      have hdist:dist (z.1,d • z.2) (z.1,(0:Fin 24→ℝ))<δ:=by
        rw [dist_eq_norm,Prod.mk_sub_mk,sub_self,sub_zero,Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)]
        exact hsmall.trans_lt hdδ
      have hzg:(z.1,d • z.2)∈G:=hGO (mem_thickening_iff.mpr ⟨_,hza,hdist⟩)
      have hsg:0<(z.1^2-1)*(g z).1:=hzg
      have hM:z.1^2-1≠0:=fun he=>by rw [he,zero_mul] at hsg;exact (lt_irrefl _ hsg)
      have hM2:0<(z.1^2-1)*(z.1^2-1):=mul_self_pos.mpr hM
      have hp:0<(1-a)*((z.1^2-1)*(z.1^2-1))+a*((z.1^2-1)*(g z).1):=by
        by_cases ha0:a=0
        · simpa [ha0] using hM2
        · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ha.2) hM2.le)
            (mul_pos (lt_of_le_of_ne ha.1 (Ne.symm ha0)) hsg)
      intro he
      have hh:=congrArg Prod.fst he
      change (1-a)*(z.1^2-1)+a*(g z).1=0 at hh
      have hm0:(z.1^2-1)*((1-a)*(z.1^2-1)+a*(g z).1)=0:=by rw [hh,mul_zero]
      rw [show (z.1^2-1)*((1-a)*(z.1^2-1)+a*(g z).1)=
        (1-a)*((z.1^2-1)*(z.1^2-1))+a*((z.1^2-1)*(g z).1) by ring] at hm0
      exact hp.ne' hm0
  · intro z; simp [H]
  · intro z; simp [H,g]

#print axioms thin_normalized_dipole_homotopy
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart1

-- Source NormalizeOppositeDipoleGerms
section PhysicalPart2
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Matrix Topology Filter
noncomputable section

abbrev DipoleIndex := Unit⊕Fin 24
def dipolePack (z:ActualDipoleCoords) : DipoleIndex→ℝ :=
  Sum.elim (fun _=>z.1) z.2
def dipoleUnpack (z:DipoleIndex→ℝ) : ActualDipoleCoords :=
  (z (Sum.inl ()),fun i=>z (Sum.inr i))
theorem dipolePack_unpack (z:DipoleIndex→ℝ):dipolePack (dipoleUnpack z)=z:=by
  funext i;cases i with
  | inl j=>cases j;rfl
  | inr j=>rfl
theorem dipoleUnpack_pack (z:ActualDipoleCoords):dipoleUnpack (dipolePack z)=z:=rfl
theorem dipolePack_zero_iff (z:ActualDipoleCoords):dipolePack z=0↔z=0:=by
  constructor
  · intro h;have he:=congrArg dipoleUnpack h;exact (dipoleUnpack_pack z).symm.trans (he.trans rfl)
  · rintro rfl;funext i;cases i <;> rfl

theorem continuous_dipolePack:Continuous dipolePack:=by
  apply continuous_pi;intro i;cases i with
  | inl j=>exact continuous_fst
  | inr j=>exact (continuous_apply j).comp continuous_snd

theorem continuous_dipoleUnpack:Continuous dipoleUnpack:=
  (continuous_apply (Sum.inl ())).prodMk (continuous_pi (fun i=>continuous_apply (Sum.inr i)))

def dipoleAxis : DipoleIndex→ℝ := Pi.single (Sum.inl ()) 1

theorem dipolePack_axis (t:ℝ):dipolePack (t,0)=t • dipoleAxis:=by
  funext i
  cases i with
  | inl j=>cases j;simp [dipolePack,dipoleAxis]
  | inr j=>simp [dipolePack,dipoleAxis]

def flipDipoleAxis : Matrix DipoleIndex DipoleIndex ℝ :=
  fromBlocks (-1 : Matrix Unit Unit ℝ) 0 0 (1:Matrix (Fin 24) (Fin 24) ℝ)

theorem flipDipoleAxis_det : flipDipoleAxis.det= -1:=by
  rw [flipDipoleAxis,det_fromBlocks_zero₂₁,det_one,mul_one,det_unique]
  simp

theorem flipDipoleAxis_apply (s:ℝ) (y:Fin 24→ℝ):
    flipDipoleAxis *ᵥ dipolePack (s,y)=dipolePack (-s,y):=by
  unfold flipDipoleAxis dipolePack
  rw [Matrix.fromBlocks_mulVec]
  simp only [Matrix.zero_mulVec,Matrix.one_mulVec,add_zero,zero_add,Matrix.neg_mulVec]
  ext i
  cases i <;> rfl

/-- Actual opposite affine germs with determinant signs −,+ can be aligned
by a globally continuous positive frame that is constant on the true
germ bands. The normalized field has the correct actual axis profile
and the exact transverse coordinate equalities, so the verified thin
dipole boundary homotopy applies. No homotopy or Euler hypothesis. -/
theorem normalize_opposite_dipole_germs
    (f:ActualDipoleCoords→ActualDipoleCoords) (hf:Continuous f)
    {η ε:ℝ} (hη:0<η) (hη1:η<1) (hε:0<ε)
    (L R:Matrix DipoleIndex DipoleIndex ℝ) (hL:L.det<0) (hR:0<R.det)
    (hleft:∀ t:ℝ,∀ y:Fin 24→ℝ,|t+1|≤η→‖y‖≤ε→
      dipolePack (f (t,y))=L*ᵥdipolePack (t+1,y))
    (hright:∀ t:ℝ,∀ y:Fin 24→ℝ,|t-1|≤η→‖y‖≤ε→
      dipolePack (f (t,y))=R*ᵥdipolePack (t-1,y))
    (hn:∀ t:ℝ,|t|≤2→t≠(-1:ℝ)→t≠1→f (t,0)≠0):
    ∃ A:ℝ→Matrix DipoleIndex DipoleIndex ℝ,Continuous A ∧
      (∀ t,0<(A t).det) ∧
      ∃ g:ActualDipoleCoords→ActualDipoleCoords,Continuous g ∧
        (∀ z,dipolePack (f z)=A z.1*ᵥdipolePack (g z)) ∧
        (∀ t:ℝ,|t|≤2→g (t,0)=(dipoleAxisScalar t,0)) ∧
        (∀ t y,(|t+1|≤η/2∨|t-1|≤η/2)→‖y‖≤ε→(g (t,y)).2=y) := by
  let L':Matrix DipoleIndex DipoleIndex ℝ:=L*flipDipoleAxis
  have hL':0<L'.det:=by
    change 0<(L*flipDipoleAxis).det
    rw [Matrix.det_mul,flipDipoleAxis_det,mul_neg_one]
    exact neg_pos.mpr hL
  let v:ℝ→DipoleIndex→ℝ:=fun t=>dipolePack (f (t,0))
  have hv:Continuous v:=continuous_dipolePack.comp (hf.comp (continuous_id.prodMk continuous_const))
  have hl (t:ℝ) (ht:|t+1|≤η):v t=(-(t+1)) • (L'*ᵥdipoleAxis):=by
    change dipolePack (f (t,0))=_
    have hh:=hleft t 0 ht (by simp [hε.le])
    rw [hh,dipolePack_axis]
    have he:flipDipoleAxis*ᵥdipoleAxis= -dipoleAxis:=by
      have h:=flipDipoleAxis_apply 1 0
      rw [dipolePack_axis,dipolePack_axis,one_smul] at h
      simpa using h
    rw [show L'*ᵥdipoleAxis=L*ᵥ(flipDipoleAxis*ᵥdipoleAxis) by rw [←Matrix.mulVec_mulVec],
      he,Matrix.mulVec_neg,Matrix.mulVec_smul]
    rw [neg_smul,smul_neg,neg_neg]
  have hr (t:ℝ) (ht:|t-1|≤η):v t=(t-1) • (R*ᵥdipoleAxis):=by
    change dipolePack (f (t,0))=_
    rw [hright t 0 ht (by simp [hε.le]),dipolePack_axis,Matrix.mulVec_smul]
  have hneAxis:dipoleAxis≠0:=by
    intro h;have hh:=congrFun h (Sum.inl ());simp [dipoleAxis] at hh
  have hLne:L'*ᵥdipoleAxis≠0:=by
    intro h
    apply hneAxis
    exact Matrix.eq_zero_of_mulVec_eq_zero hL'.ne' h
  have hRne:R*ᵥdipoleAxis≠0:=by
    intro h
    apply hneAxis
    exact Matrix.eq_zero_of_mulVec_eq_zero hR.ne' h
  have hvne (t:ℝ) (ht:|t|≤2) (h1:t≠(-1:ℝ)) (h2:t≠1):v t≠0:=
    fun h=>hn t ht h1 h2 ((dipolePack_zero_iff _).mp h)
  obtain ⟨u,hu,huEq,huNz,huL,huR⟩:=dipole_axis_direction v hv
    (L'*ᵥdipoleAxis) (R*ᵥdipoleAxis) hLne hRne hη hη1 hl hr hvne
  obtain ⟨A,hAc,hAp,hAaxis,hAL,hAR⟩:=axis_frame_with_germ_bands (0:Fin 24) u hu hη hη1
    (fun t ht=>huNz t (abs_le.mpr ht)) L' R hL' hR huL huR
  have hAi:Continuous (fun t:ℝ=>(A t)⁻¹):=by
    apply continuous_iff_continuousAt.mpr
    intro t
    apply ContinuousAt.comp (continuousAt_matrix_inv _ ?_) hAc.continuousAt
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (hAp t).ne'
  let g:ActualDipoleCoords→ActualDipoleCoords:=fun z=>
    dipoleUnpack ((A z.1)⁻¹*ᵥdipolePack (f z))
  have hgc:Continuous g:=continuous_dipoleUnpack.comp
    ((hAi.comp continuous_fst).matrix_mulVec (continuous_dipolePack.comp hf))
  have hAg (t:ℝ):IsUnit (A t).det:=isUnit_iff_ne_zero.mpr (hAp t).ne'
  refine ⟨A,hAc,hAp,g,hgc,?_,?_,?_⟩
  · intro z
    change dipolePack (f z)=A z.1*ᵥdipolePack (dipoleUnpack ((A z.1)⁻¹*ᵥdipolePack (f z)))
    rw [dipolePack_unpack,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (hAg z.1),Matrix.one_mulVec]
  · intro t ht
    have hmem:t∈Icc (-2:ℝ) 2:=abs_le.mp ht
    change dipoleUnpack ((A t)⁻¹*ᵥv t)=(dipoleAxisScalar t,0)
    rw [huEq,←hAaxis t hmem,Matrix.mulVec_smul,Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (hAg t),Matrix.one_mulVec]
    change dipoleUnpack (dipoleAxisScalar t • dipoleAxis)=_
    rw [←dipolePack_axis,dipoleUnpack_pack]
  · intro t y hnear hy
    rcases hnear with hnL|hnR
    · have ht:|t+1|≤η:=hnL.trans (by linarith)
      change (dipoleUnpack ((A t)⁻¹*ᵥdipolePack (f (t,y)))).2=y
      rw [hleft t y ht hy,hAL _ hnL]
      have he:dipolePack (t+1,y)=flipDipoleAxis*ᵥdipolePack (-(t+1),y):=by
        rw [flipDipoleAxis_apply,neg_neg]
      have he':L*ᵥdipolePack (t+1,y)=L'*ᵥdipolePack (-(t+1),y):=by
        rw [he,Matrix.mulVec_mulVec]
      rw [he',Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hL'.ne'),Matrix.one_mulVec,dipoleUnpack_pack]
    · have ht:|t-1|≤η:=hnR.trans (by linarith)
      change (dipoleUnpack ((A t)⁻¹*ᵥdipolePack (f (t,y)))).2=y
      rw [hright t y ht hy,hAR _ hnR,Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hR.ne'),Matrix.one_mulVec,dipoleUnpack_pack]

#print axioms normalize_opposite_dipole_germs
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart2

-- Source ActualDipoleAffineChart
section PhysicalPart3
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Metric Matrix Topology Filter
noncomputable section
set_option maxRecDepth 1600
set_option maxHeartbeats 900000

def dipoleFlatIndex : DipoleIndex≃Fin 25:=
  Fintype.equivFinOfCardEq (by simp [DipoleIndex])

def dipoleFlatLinear : (DipoleIndex→ℝ)≃L[ℝ](Fin 25→ℝ):=
  (LinearEquiv.piCongrLeft' ℝ (fun _ : DipoleIndex=>ℝ) dipoleFlatIndex).toContinuousLinearEquiv

theorem dipoleFlatLinear_bound (z:ActualDipoleCoords) {r:ℝ} (hr:0≤r)
    (h₁:|z.1|≤r) (h₂:‖z.2‖≤r):
    ‖dipoleFlatLinear (dipolePack z)‖≤r:=by
  rw [pi_norm_le_iff_of_nonneg hr]
  intro i
  change ‖dipolePack z (dipoleFlatIndex.symm i)‖≤r
  rcases dipoleFlatIndex.symm i with j|j
  · exact h₁
  · exact (pi_norm_le_iff_of_nonneg hr).mp h₂ j

def actualDipoleFlatCoord (q:(Fin 25→ℝ)) (a:ℝ) (z:ActualDipoleCoords):(Fin 25→ℝ):=
  q+a • dipoleFlatLinear (dipolePack z)

def actualDipoleFlatInv (q:(Fin 25→ℝ)) (a:ℝ) (z:(Fin 25→ℝ)):ActualDipoleCoords:=
  dipoleUnpack (dipoleFlatLinear.symm (a⁻¹ • (z-q)))

theorem actualDipoleFlatCoord_continuous (q:(Fin 25→ℝ)) (a:ℝ):Continuous (actualDipoleFlatCoord q a):=
  continuous_const.add ((dipoleFlatLinear.continuous.comp continuous_dipolePack).const_smul a)

theorem actualDipoleFlatInv_continuous (q:(Fin 25→ℝ)) (a:ℝ):Continuous (actualDipoleFlatInv q a):=
  continuous_dipoleUnpack.comp (dipoleFlatLinear.symm.continuous.comp ((continuous_id.sub continuous_const).const_smul a⁻¹))

theorem actualDipoleFlatInv_left (q:(Fin 25→ℝ)) (a:ℝ) (ha:a≠0) (z:ActualDipoleCoords):
    actualDipoleFlatInv q a (actualDipoleFlatCoord q a z)=z:=by
  unfold actualDipoleFlatInv actualDipoleFlatCoord
  rw [add_sub_cancel_left,smul_smul,inv_mul_cancel₀ ha,one_smul,
    dipoleFlatLinear.symm_apply_apply,dipoleUnpack_pack]

theorem actualDipoleFlatInv_right (q:(Fin 25→ℝ)) (a:ℝ) (ha:a≠0) (z:(Fin 25→ℝ)):
    actualDipoleFlatCoord q a (actualDipoleFlatInv q a z)=z:=by
  unfold actualDipoleFlatCoord actualDipoleFlatInv
  rw [dipolePack_unpack,dipoleFlatLinear.apply_symm_apply,smul_smul,mul_inv_cancel₀ ha,one_smul]
  abel

theorem actualDipoleFlatCoord_ball (q:(Fin 25→ℝ)) {a r:ℝ} (ha:0<a) (har:2*a<r)
    (z:ActualDipoleCoords) (hz:z∈TubeFull25):actualDipoleFlatCoord q a z∈ball q r:=by
  have hy:‖z.2‖≤2:=by
    apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
    intro i
    exact ((supNorm24_le_iff.mp hz.2 i)).trans (by norm_num)
  -- Derive the bound from the original sup norm rather than another metric.
  have hpack:=dipoleFlatLinear_bound z (by norm_num : (0:ℝ)≤2) hz.1 hy
  rw [mem_ball,dist_eq_norm,actualDipoleFlatCoord,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos ha]
  exact (mul_le_mul_of_nonneg_left hpack ha.le).trans_lt (by simpa [mul_comm] using har)

def actualDipoleMatrix (a:ℝ) (L:(Fin 25→ℝ)≃L[ℝ](Fin 25→ℝ)):Matrix DipoleIndex DipoleIndex ℝ:=
  LinearMap.toMatrix' (a • (dipoleFlatLinear.symm.toLinearEquiv.toLinearMap ∘ₗ
    L.toLinearEquiv.toLinearMap ∘ₗ dipoleFlatLinear.toLinearEquiv.toLinearMap))

theorem actualDipoleMatrix_det (a:ℝ) (L:(Fin 25→ℝ)≃L[ℝ](Fin 25→ℝ)):
    (actualDipoleMatrix a L).det=a^25*LinearMap.det L.toLinearEquiv.toLinearMap:=by
  have hdet:LinearMap.det (dipoleFlatLinear.symm.toLinearEquiv.toLinearMap ∘ₗ
      L.toLinearEquiv.toLinearMap ∘ₗ dipoleFlatLinear.toLinearEquiv.toLinearMap)=
      LinearMap.det L.toLinearEquiv.toLinearMap:=
    LinearMap.det_conj L.toLinearEquiv.toLinearMap dipoleFlatLinear.toLinearEquiv.symm
  rw [actualDipoleMatrix,LinearMap.det_toMatrix',LinearMap.det_smul,hdet]
  simp [DipoleIndex]

theorem actualDipoleMatrix_apply (a:ℝ) (L:(Fin 25→ℝ)≃L[ℝ](Fin 25→ℝ)) (z:DipoleIndex→ℝ):
    actualDipoleMatrix a L *ᵥ z=dipoleFlatLinear.symm (L (a • dipoleFlatLinear z)):=by
  rw [actualDipoleMatrix,LinearMap.toMatrix'_mulVec]
  change a • dipoleFlatLinear.symm (L (dipoleFlatLinear z))=_
  rw [map_smul,map_smul]

theorem actualDipoleFlatCoord_diff (q:(Fin 25→ℝ)) (a t c:ℝ) (y:Fin 24→ℝ):
    actualDipoleFlatCoord q a (t,y)=
      actualDipoleFlatCoord q a (c,0)+a • dipoleFlatLinear (dipolePack (t-c,y)):=by
  have he:dipolePack (t,y)=dipolePack (c,0)+dipolePack (t-c,y):=by
    funext i
    rcases i with j|j
    · change t=c+(t-c);ring
    · change y j=0+y j;ring
  unfold actualDipoleFlatCoord
  rw [he,map_add,smul_add]
  abel

#print axioms actualDipoleFlatInv_left
#print axioms actualDipoleFlatCoord_ball
#print axioms actualDipoleMatrix_det
#print axioms actualDipoleMatrix_apply
#print axioms actualDipoleFlatCoord_diff
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart3

-- Source FullTubeBoundaryHomotopy
section PhysicalPart4
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Topology
noncomputable section
abbrev TubeCoord := ℝ × (Fin 24 → ℝ)

def tubeRadius (z : TubeCoord) : ℝ :=
  max (|z.1|/2) (supNorm24 z.2)

theorem continuous_tubeRadius : Continuous tubeRadius :=
  ((continuous_abs.comp continuous_fst).div_const 2).max
    (continuous_supNorm24.comp continuous_snd)

theorem tubeRadius_nonneg (z : TubeCoord) : 0≤tubeRadius z :=
  (supNorm24_nonneg z.2).trans (le_max_right _ _)

theorem fullTube_radius_iff (z : TubeCoord) : z∈TubeFull25 ↔ tubeRadius z≤1 := by
  unfold TubeFull25 tubeRadius
  change (|z.1|≤2 ∧ supNorm24 z.2≤1) ↔ _
  rw [max_le_iff]
  constructor <;> rintro ⟨h1,h2⟩ <;> exact ⟨by linarith only [h1],h2⟩

theorem fullBdry_radius_iff (z : TubeCoord) : z∈TubeFullBdry ↔ tubeRadius z=1 := by
  unfold TubeFullBdry
  change (z∈TubeFull25 ∧ (|z.1|=2 ∨ supNorm24 z.2=1)) ↔ _
  rw [fullTube_radius_iff]
  constructor
  · rintro ⟨hr,h | h⟩
    · apply le_antisymm hr
      exact (show (1:ℝ)≤|z.1|/2 by linarith only [h]).trans (le_max_left _ _)
    · exact le_antisymm hr (h.symm ▸ le_max_right _ _)
  · intro hr
    refine ⟨hr.le,?_⟩
    unfold tubeRadius at hr
    rcases le_total (|z.1|/2) (supNorm24 z.2) with h|h
    · right; rwa [max_eq_right h] at hr
    · left; rw [max_eq_left h] at hr; linarith only [hr]

theorem tubeRadius_smul (a : ℝ) (ha : 0≤a) (z : TubeCoord) :
    tubeRadius (a • z)=a*tubeRadius z := by
  change max (|a*z.1|/2) (supNorm24 (a • z.2))=a*max (|z.1|/2) (supNorm24 z.2)
  rw [abs_mul,abs_of_nonneg ha,supNorm24_smul ha]
  rw [show a*|z.1|/2=a*(|z.1|/2) by ring]
  rcases le_total (|z.1|/2) (supNorm24 z.2) with h|h
  · rw [max_eq_right h,max_eq_right (mul_le_mul_of_nonneg_left h ha)]
  · rw [max_eq_left h,max_eq_left (mul_le_mul_of_nonneg_left h ha)]

/-- If the actual encoded boundary field is nonzero-homotopic to the
standard dipole boundary, an explicit radial annulus and cancelled
dipole fill the entire 25-dimensional tube. No degree theorem is assumed
as an axiom. The homotopy is the remaining geometric cancellation input. -/
theorem fullTube_boundary_homotopy_fill
    (v : TubeCoord→TubeCoord) (H : ℝ×TubeCoord→TubeCoord)
    (hc : ContinuousOn H (Icc 0 1 ×ˢ TubeFullBdry))
    (hn : ∀ t∈Icc (0:ℝ) 1, ∀ z∈TubeFullBdry,H (t,z)≠0)
    (h0 : ∀ z∈TubeFullBdry,H (0,z)=modelDipole25 z)
    (h1 : ∀ z∈TubeFullBdry,H (1,z)=v z) :
    ∃ g : TubeCoord→TubeCoord, ContinuousOn g TubeFull25 ∧
      (∀ z∈TubeFull25,g z≠0) ∧ EqOn g v TubeFullBdry := by
  let inner : Set TubeCoord := {z | tubeRadius z≤1/2}
  let outer : Set TubeCoord := {z | 1/2≤tubeRadius z ∧ tubeRadius z≤1}
  let a : TubeCoord→TubeCoord := fun z=>cancelledDipole25 ((2:ℝ) • z)
  let radial : TubeCoord→TubeCoord := fun z => (tubeRadius z)⁻¹ • z
  let b : TubeCoord→TubeCoord := fun z=>H (2*tubeRadius z-1,radial z)
  have hic : IsClosed inner := isClosed_le continuous_tubeRadius continuous_const
  have hoc : IsClosed outer :=
    (isClosed_le continuous_const continuous_tubeRadius).inter
      (isClosed_le continuous_tubeRadius continuous_const)
  have hcov : TubeFull25=inner∪outer := by
    ext z
    rw [fullTube_radius_iff]
    change tubeRadius z≤1 ↔ tubeRadius z≤1/2 ∨ (1/2≤tubeRadius z ∧ tubeRadius z≤1)
    constructor
    · intro hz; rcases le_total (tubeRadius z) (1/2) with h|h
      · exact Or.inl h
      · exact Or.inr ⟨h,hz⟩
    · rintro (h|h)
      · linarith only [h]
      · exact h.2
  have hbdy (z : TubeCoord) (hz : z∈outer) : radial z∈TubeFullBdry := by
    have hp : 0<tubeRadius z := by have h := hz.1; linarith
    rw [fullBdry_radius_iff]
    change tubeRadius ((tubeRadius z)⁻¹ • z)=1
    rw [tubeRadius_smul _ (inv_nonneg.mpr hp.le),inv_mul_cancel₀ hp.ne']
  have haMem (z : TubeCoord) (hz : z∈inner) : (2:ℝ) • z∈TubeFull25 := by
    rw [fullTube_radius_iff,tubeRadius_smul _ (by norm_num)]
    have h : tubeRadius z≤1/2 := hz
    linarith only [h]
  have hrad : ContinuousOn radial outer := by
    exact (continuous_tubeRadius.continuousOn.inv₀ (fun z hz=>by have h:=hz.1; exact ne_of_gt (by linarith))).smul continuous_id.continuousOn
  have hbcont : ContinuousOn b outer := hc.comp
    ((((continuous_const.mul continuous_tubeRadius).sub continuous_const).continuousOn).prodMk hrad)
    (fun z hz=>⟨⟨by have h:=hz.1; linarith,by have h:=hz.2; linarith⟩,hbdy z hz⟩)
  have hconta : Continuous a := continuous_cancelledDipole25.comp ((continuous_const : Continuous (fun _ : TubeCoord => (2:ℝ))).smul continuous_id)
  have hmatch : EqOn a b (inner∩outer) := by
    intro z hz
    have hr : tubeRadius z=1/2 := le_antisymm hz.1 hz.2.1
    have hrb : radial z=(2:ℝ) • z := by unfold radial; rw [hr]; norm_num
    have ht : 2*tubeRadius z-1=0 := by rw [hr]; ring
    dsimp [a,b]
    rw [ht,h0 _ (hbdy z hz.2),hrb]
    exact cancelledDipole25_eq_on_bdry (hrb ▸ hbdy z hz.2)
  let g : TubeCoord→TubeCoord := inner.piecewise a b
  have hga : EqOn g a inner := fun z hz=>piecewise_eq_of_mem inner a b hz
  have hgb : EqOn g b outer := by
    intro z hz
    by_cases hi : z∈inner
    · exact (hga hi).trans (hmatch ⟨hi,hz⟩)
    · exact piecewise_eq_of_notMem inner a b hi
  have hgcont : ContinuousOn g TubeFull25 := by
    rw [hcov]
    exact (hconta.continuousOn.congr hga).union_of_isClosed (hbcont.congr hgb) hic hoc
  refine ⟨g,hgcont,?_,?_⟩
  · intro z hz
    rw [hcov] at hz
    rcases hz with hz|hz
    · rw [hga hz]; exact cancelledDipole25_ne_zero (haMem z hz)
    · rw [hgb hz]; exact hn _ ⟨by have h:=hz.1; linarith,by have h:=hz.2; linarith⟩ _ (hbdy z hz)
  · intro z hz
    have hr := (fullBdry_radius_iff z).mp hz
    have ho : z∈outer := ⟨by rw [hr]; norm_num,hr.le⟩
    rw [hgb ho]
    dsimp [b,radial]
    rw [hr]
    norm_num
    exact h1 z hz

#print axioms fullTube_boundary_homotopy_fill
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart4

-- Source OppositeDipoleLocalReplacement
section PhysicalPart5
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Matrix Topology
noncomputable section
set_option maxHeartbeats 900000

/-- Complete local cancellation of two opposite transverse affine germs
of an actual continuous vector field on one Euclidean chart. Only the
actual axial segment is required to avoid other zeros. The positive
moving frame and a common thin tube are constructed, and the original
values on the entire tube boundary are retained exactly. -/
theorem opposite_dipole_local_replacement
    (f:ActualDipoleCoords→ActualDipoleCoords) (hf:Continuous f)
    {η ε:ℝ} (hη:0<η) (hη1:η<1) (hε:0<ε)
    (L R:Matrix DipoleIndex DipoleIndex ℝ) (hL:L.det<0) (hR:0<R.det)
    (hleft:∀ t:ℝ,∀ y:Fin 24→ℝ,|t+1|≤η→‖y‖≤ε→
      dipolePack (f (t,y))=L*ᵥdipolePack (t+1,y))
    (hright:∀ t:ℝ,∀ y:Fin 24→ℝ,|t-1|≤η→‖y‖≤ε→
      dipolePack (f (t,y))=R*ᵥdipolePack (t-1,y))
    (hn:∀ t:ℝ,|t|≤2→t≠(-1:ℝ)→t≠1→f (t,0)≠0):
    ∃ d:ℝ,0<d ∧ d≤ε ∧ d≤1 ∧
      ∃ out:ActualDipoleCoords→ActualDipoleCoords,ContinuousOn out TubeFull25 ∧
        (∀ z∈TubeFull25,out z≠0) ∧
        EqOn out (fun z=>f (z.1,d • z.2)) TubeFullBdry := by
  obtain ⟨A,hAc,hAp,g,hgc,hEq,hAxis,hGerm⟩:=normalize_opposite_dipole_germs
    f hf hη hη1 hε L R hL hR hleft hright hn
  have hAxisSign (t:ℝ) (ht:|t|≤2) (h₁:η/2≤|t-1|) (h₂:η/2≤|t+1|):
      0<(t^2-1)*(g (t,0)).1 := by
    rw [hAxis t ht]
    change 0<(t^2-1)*(|t|-1)
    have hne:|t|-1≠0:=by
      intro he
      have hzero:dipoleAxisScalar t=0:=he
      rcases (dipoleAxisScalar_zero t).mp hzero with h|h
      · rw [h] at h₂;norm_num at h₂;linarith
      · rw [h] at h₁;norm_num at h₁;linarith
    rw [←sq_abs]
    rw [show (|t|^2-1)*(|t|-1)=(|t|-1)^2*(|t|+1) by ring]
    exact mul_pos (sq_pos_of_ne_zero hne) (by positivity)
  obtain ⟨d,hd,hdε,hd1,H,hH,hHnz,hH0,hH1⟩:=thin_normalized_dipole_homotopy
    g hgc (by positivity : 0<η/2) (by linarith : η/2<1) hε hAxisSign (fun t y h hy=>hGerm t y h.symm hy)
  obtain ⟨q,hq,hqn,hqe⟩:=fullTube_boundary_homotopy_fill (thinDipoleRead g d) H
    hH.continuousOn hHnz (fun z _=>hH0 z) (fun z _=>hH1 z)
  let out:ActualDipoleCoords→ActualDipoleCoords:=fun z=>
    dipoleUnpack (A z.1*ᵥdipolePack ((q z).1,d • (q z).2))
  have hpack:ContinuousOn (fun z:ActualDipoleCoords=>dipolePack ((q z).1,d • (q z).2)) TubeFull25:=
    continuous_dipolePack.comp_continuousOn
      ((continuous_fst.comp_continuousOn hq).prodMk
        ((continuous_snd.comp_continuousOn hq).const_smul d))
  have hmul:Continuous (fun z:Matrix DipoleIndex DipoleIndex ℝ×(DipoleIndex→ℝ)=>z.1*ᵥz.2):=
    continuous_fst.matrix_mulVec continuous_snd
  have hout:ContinuousOn out TubeFull25:=continuous_dipoleUnpack.comp_continuousOn
    (hmul.comp_continuousOn ((hAc.comp continuous_fst).continuousOn.prodMk hpack))
  refine ⟨d,hd,hdε,hd1,out,hout,?_,?_⟩
  · intro z hz hzero
    have he:=congrArg dipolePack hzero
    change dipolePack (dipoleUnpack (A z.1*ᵥdipolePack ((q z).1,d • (q z).2)))=dipolePack 0 at he
    rw [dipolePack_unpack] at he
    have hpack0:dipolePack (0:ActualDipoleCoords)=0:=(dipolePack_zero_iff _).mpr rfl
    rw [hpack0] at he
    have hh:=Matrix.eq_zero_of_mulVec_eq_zero (hAp z.1).ne' he
    have h0:((q z).1,d • (q z).2)=0:=(dipolePack_zero_iff _).mp hh
    apply hqn z hz
    have h1:=congrArg Prod.fst h0
    have h2:=congrArg Prod.snd h0
    exact Prod.ext h1 ((smul_eq_zero.mp h2).resolve_left hd.ne')
  · intro z hz
    change dipoleUnpack (A z.1*ᵥdipolePack ((q z).1,d • (q z).2))=f (z.1,d • z.2)
    rw [hqe hz]
    change dipoleUnpack (A z.1*ᵥdipolePack
      ((g (z.1,d • z.2)).1,d • (d⁻¹ • (g (z.1,d • z.2)).2)))=_
    rw [smul_smul,mul_inv_cancel₀ hd.ne',one_smul]
    rw [show ((g (z.1,d • z.2)).1,(g (z.1,d • z.2)).2)=g (z.1,d • z.2) from rfl,
      ←hEq (z.1,d • z.2),dipoleUnpack_pack]

#print axioms opposite_dipole_local_replacement
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart5

-- Source OppositeDipolePackedFill
section PhysicalPart6
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Matrix Topology
noncomputable section
set_option maxHeartbeats 200000

/-- The same original pure hypotheses, grouped solely to control
elaboration when consumed by the large physical chart proof. -/
def OppositeDipoleGermData (f:ActualDipoleCoords→ActualDipoleCoords)
    (η ε:ℝ) (L R:Matrix DipoleIndex DipoleIndex ℝ):Prop :=
  Continuous f ∧ 0<η ∧ η<1 ∧ 0<ε ∧ L.det<0 ∧ 0<R.det ∧
  (∀ t:ℝ,∀ y:Fin 24→ℝ,|t+1|≤η→‖y‖≤ε→
    dipolePack (f (t,y))=L*ᵥdipolePack (t+1,y)) ∧
  (∀ t:ℝ,∀ y:Fin 24→ℝ,|t-1|≤η→‖y‖≤ε→
    dipolePack (f (t,y))=R*ᵥdipolePack (t-1,y)) ∧
  (∀ t:ℝ,|t|≤2→t≠(-1:ℝ)→t≠1→f (t,0)≠0)

theorem opposite_dipole_packed_fill (f:ActualDipoleCoords→ActualDipoleCoords)
    (η ε:ℝ) (L R:Matrix DipoleIndex DipoleIndex ℝ)
    (H:OppositeDipoleGermData f η ε L R):
    ∃ d:ℝ,0<d ∧ d≤ε ∧ d≤1 ∧
      ∃ out:ActualDipoleCoords→ActualDipoleCoords,ContinuousOn out TubeFull25 ∧
        (∀ z∈TubeFull25,out z≠0) ∧
        EqOn out (fun z=>f (z.1,d • z.2)) TubeFullBdry:=by
  obtain ⟨hf,hη,hη1,hε,hL,hR,hleft,hright,haxis⟩:=H
  exact opposite_dipole_local_replacement f hf hη hη1 hε L R hL hR hleft hright haxis

#print axioms opposite_dipole_packed_fill
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart6

-- Source DipoleReadReindex
section PhysicalPart7
@[expose] public section
namespace MultiplicationBudget.DropUnion
noncomputable section
set_option maxHeartbeats 150000
/-- Exact reindexing from the physical dual read ordering to the
Euclidean dipole ordering. The reindexing is identical for input and
output, so determinants use the already verified conjugation formula. -/
theorem dipoleFlat_reindex {I:Type*} (j:I≃Fin 25) (v:I→ℝ) (y:DipoleIndex→ℝ)
    (h:y ∘ (j.trans dipoleFlatIndex.symm)=v):
    y=dipoleFlatLinear.symm (v ∘ j.symm):=by
  apply dipoleFlatLinear.injective
  rw [dipoleFlatLinear.apply_symm_apply]
  funext k
  change y (dipoleFlatIndex.symm k)=v (j.symm k)
  have hh:=congrFun h (j.symm k)
  change y (dipoleFlatIndex.symm (j (j.symm k)))=v (j.symm k) at hh
  rwa [j.apply_symm_apply] at hh
#print axioms dipoleFlat_reindex
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart7

-- Source ActualTubeClamp
section PhysicalPart8
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Metric Filter Topology
noncomputable section
/-- Clamp the actual full physical tube to itself, preserving every
boundary value without assuming a globally defined chart. -/
def actualTubeClamp (z:TubeCoord):TubeCoord:=
  (max 1 (tubeRadius z))⁻¹ • z

theorem actualTubeClamp_continuous:Continuous actualTubeClamp:=by
  unfold actualTubeClamp
  exact ((continuous_const.max continuous_tubeRadius).inv₀
    (fun z=>ne_of_gt ((show (0:ℝ)<1 by norm_num).trans_le (le_max_left _ _)))).smul continuous_id

theorem actualTubeClamp_mem (z:TubeCoord):actualTubeClamp z∈TubeFull25:=by
  have hpos:0<max 1 (tubeRadius z):=(show (0:ℝ)<1 by norm_num).trans_le (le_max_left _ _)
  rw [fullTube_radius_iff,actualTubeClamp,tubeRadius_smul _ (inv_nonneg.mpr hpos.le)]
  calc _ ≤ (max 1 (tubeRadius z))⁻¹ * max 1 (tubeRadius z) :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) (inv_nonneg.mpr hpos.le)
    _=1:=inv_mul_cancel₀ hpos.ne'

theorem actualTubeClamp_eq {z:TubeCoord}(hz:z∈TubeFull25):actualTubeClamp z=z:=by
  rw [actualTubeClamp,max_eq_left ((fullTube_radius_iff _).mp hz),inv_one,one_smul]


#print axioms actualTubeClamp_eq
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart8

-- Source TubeReadExtensionCore
section PhysicalPart9
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Metric Filter Topology
noncomputable section
set_option maxHeartbeats 180000

/-- Extend the readout of the original compact tube by its exact radial
clamp. Retains every component of the guarded readout on the entire tube. -/
theorem tube_read_extension {I:Type*} (read:ActualDipoleCoords→(I→ℝ))
    (hread:ContinuousOn read TubeFull25) (e:I≃DipoleIndex):
    ∃ f:ActualDipoleCoords→ActualDipoleCoords,Continuous f ∧
      ∀ z∈TubeFull25,dipolePack (f z)∘e=read z := by
  let r:(I→ℝ)→DipoleIndex→ℝ:=fun u=>u ∘ e.symm
  have hr:Continuous r:=continuous_pi (fun i=>continuous_apply (e.symm i))
  let f:=dipoleUnpack ∘ r ∘ read ∘ actualTubeClamp
  have hf:Continuous f:=continuous_dipoleUnpack.comp
    (hr.comp (hread.comp_continuous actualTubeClamp_continuous actualTubeClamp_mem))
  refine ⟨f,hf,?_⟩
  intro z hz
  change dipolePack (dipoleUnpack (r (read (actualTubeClamp z)))) ∘ e=read z
  rw [actualTubeClamp_eq hz,dipolePack_unpack]
  funext j
  change read z (e.symm (e j))=read z j
  rw [e.symm_apply_apply]
#print axioms tube_read_extension
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart9
