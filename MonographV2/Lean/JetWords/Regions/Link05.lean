import JetWords.Regions.Link04
import MaskedRowFoldSound
import SevenConeTopological
import SevenDirectGuard

-- SevenConeAffineMargins.lean
section
open Set
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 1500000

/-- The exact original row radius for x_i in the joint box. -/
def sevenConePointWidth (d : SevenConeBoxData) (i : Fin 37) : ℝ :=
  (∑ j : Fin 36, |d.V0 i j| * d.r j) + ∑ j : Fin 38, |d.L0 i j| * d.e j

theorem sevenConePoint_width (d : SevenConeBoxData) (w : SevenConeJoin)
    (hw : w∈RealBox (sevenConeBoxLo d) (sevenConeBoxHi d)) (i : Fin 37) :
    |sevenConePoint d w i-d.x0 i| ≤ sevenConePointWidth d i := by
  have hz (j : Fin 36) : |leftPart (m:=36) (n:=38) w j| ≤ d.r j := by
    have hl := hw.1 (Fin.castAdd 38 j)
    have hu := hw.2 (Fin.castAdd 38 j)
    simp only [sevenConeBoxLo,sevenConeBoxHi,normalized_pack_left] at hl hu
    exact abs_le.mpr ⟨hl,hu⟩
  have hθ (j : Fin 38) : |rightPart (m:=36) (n:=38) w j-d.p j| ≤ d.e j := by
    have hl := hw.1 (Fin.natAdd 36 j)
    have hu := hw.2 (Fin.natAdd 36 j)
    simp only [sevenConeBoxLo,sevenConeBoxHi,normalized_pack_right] at hl hu
    change d.p j-d.e j≤rightPart (m:=36) (n:=38) w j at hl
    change rightPart (m:=36) (n:=38) w j≤d.p j+d.e j at hu
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  let u := ∑ j:Fin 36,d.V0 i j*leftPart (m:=36) (n:=38) w j
  let t := ∑ j:Fin 38,d.L0 i j*(rightPart (m:=36) (n:=38) w j-d.p j)
  have hu : |u| ≤ ∑ j:Fin 36,|d.V0 i j| * d.r j := by
    calc
      _ ≤ ∑ j:Fin 36,|d.V0 i j*leftPart (m:=36) (n:=38) w j| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ _ := Finset.sum_le_sum (fun j _=>by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hz j) (abs_nonneg _))
  have ht : |t| ≤ ∑ j:Fin 38,|d.L0 i j| * d.e j := by
    calc
      _ ≤ ∑ j:Fin 38,|d.L0 i j*(rightPart (m:=36) (n:=38) w j-d.p j)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ _ := Finset.sum_le_sum (fun j _=>by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hθ j) (abs_nonneg _))
  change |d.x0 i+u+t-d.x0 i| ≤ sevenConePointWidth d i
  rw [show d.x0 i+u+t-d.x0 i=u+t by ring]
  exact (abs_add_le u t).trans (add_le_add hu ht)

/-- The exact two original box-0 xi margin tests and kappa positivity. -/
theorem sevenConeBox_affine_margins (d : SevenConeBoxData)
    (hξlo : sevenConePointWidth d 5<d.x0 5)
    (hξhi : d.x0 5+sevenConePointWidth d 5<sevenConeEta/sevenConeC)
    (hκ : sevenConePointWidth d 21<d.x0 21)
    (w : SevenConeJoin) (hw : w∈RealBox (sevenConeBoxLo d) (sevenConeBoxHi d)) :
    0<sevenConeBoxInput d w 5 ∧
    |sevenConeBoxInput d w 5| ≤ sevenConeEta/sevenConeC ∧
    0<sevenConeBoxInput d w 21 := by
  have h5 := abs_le.mp (sevenConePoint_width d w hw (5:Fin 37))
  have h21 := abs_le.mp (sevenConePoint_width d w hw (21:Fin 37))
  have hp5 : 0<sevenConePoint d w (5:Fin 37) := by linarith [h5.1]
  have hp21 : 0<sevenConePoint d w (21:Fin 37) := by linarith [h21.1]
  have he5 : sevenConeBoxInput d w 5=sevenConePoint d w (5:Fin 37) := by
    simp [sevenConeBoxInput]
  have he21 : sevenConeBoxInput d w 21=sevenConePoint d w (21:Fin 37) := by
    simp [sevenConeBoxInput]
  rw [he5,he21,abs_of_pos hp5]
  exact ⟨hp5,by linarith [h5.2],hp21⟩

#print axioms sevenConePoint_width
#print axioms sevenConeBox_affine_margins
end
end ChapterSixVolume
end

-- SevenCentralJointExists.lean
section
open Set
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 3000000

/-- The precise original clipping map for the independent scale variable. -/
def sevenCentralClip (lo hi x:ℝ):ℝ:=max lo (min hi x)

theorem sevenCentralClip_mem (lo hi x:ℝ) (h:lo≤hi):
    lo≤sevenCentralClip lo hi x ∧ sevenCentralClip lo hi x≤hi:=by
  exact ⟨le_max_left _ _,max_le h (min_le_left _ _)⟩

/-- A fixed point of the clipped step with inward endpoint signs is
strictly interior and satisfies the original equation a=s³. -/
theorem sevenCentralClip_fixed {lo hi s a:ℝ} (hlt:lo<hi)
    (hfrom:s=lo→s^3<a) (hto:s=hi→a<s^3)
    (hfix:sevenCentralClip lo hi (s+a-s^3)=s):
    lo<s ∧ s<hi ∧ a=s^3:=by
  let t:=s+a-s^3
  change max lo (min hi t)=s at hfix
  by_cases hlow:t≤lo
  · rw [max_eq_left ((min_le_right hi t).trans hlow)] at hfix
    have h:=hfrom hfix.symm
    unfold t at hlow
    linarith
  by_cases hhigh:hi≤t
  · rw [min_eq_left hhigh,max_eq_right hlt.le] at hfix
    have h:=hto hfix.symm
    unfold t at hhigh
    linarith
  have h1:lo<t:=lt_of_not_ge hlow
  have h2:t<hi:=lt_of_not_ge hhigh
  rw [min_eq_right h2.le,max_eq_right h1.le] at hfix
  have he:a=s^3:=by unfold t at hfix;linarith
  exact ⟨by simpa only [hfix] using h1,by simpa only [hfix] using h2,he⟩

abbrev SevenCentralJoin:=Join (m:=36) (n:=1)
def sevenCentralScaleCoord (w:SevenCentralJoin):ℝ:=rightPart (m:=36) (n:=1) w 0
def sevenCentralLo (r:Fin 36→ℝ) (s0:ℝ):SevenCentralJoin:=
  pack (fun i=>-r i) (fun _=>s0)
def sevenCentralHi (r:Fin 36→ℝ) (s1:ℝ):SevenCentralJoin:=
  pack r (fun _=>s1)

/-- Original ADJOINT-CONE-44 central closed error-box times interval
Brouwer: the external entries depend on the independent scale s; the
physical equation x5=s³ is imposed by opposite endpoint signs, not by
assuming positivity of x5 at all intermediate points. -/
theorem sevenCentralJointExists (r:Fin 36→ℝ) (s0 s1:ℝ)
    (B:Matrix (Fin 36) (Fin 36) ℝ) (f:SevenCentralJoin→Fin 36→ℝ)
    (a:SevenCentralJoin→ℝ)
    (hr:∀ i,0<r i) (hs:s0<s1) (hB:Function.Injective B.mulVec)
    (hf:Continuous f) (ha:Continuous a)
    (hrows:∀ w∈RealBox (sevenCentralLo r s0) (sevenCentralHi r s1),
      ∀ i:Fin 36,|leftPart (m:=36) (n:=1) w i-(B.mulVec (f w)) i|<r i)
    (hlo:∀ w∈RealBox (sevenCentralLo r s0) (sevenCentralHi r s1),
      sevenCentralScaleCoord w=s0→s0^3<a w)
    (hhi:∀ w∈RealBox (sevenCentralLo r s0) (sevenCentralHi r s1),
      sevenCentralScaleCoord w=s1→a w<s1^3):
    ∃ w∈RealBox (sevenCentralLo r s0) (sevenCentralHi r s1),
      f w=0 ∧ s0<sevenCentralScaleCoord w ∧ sevenCentralScaleCoord w<s1 ∧
        a w=sevenCentralScaleCoord w^3:=by
  let req:SevenCentralJoin→Fin 1→ℝ:=fun w _=>
    sevenCentralClip s0 s1 (sevenCentralScaleCoord w+a w-sevenCentralScaleCoord w^3)
  have hscale:Continuous sevenCentralScaleCoord:=continuous_apply (Fin.natAdd 36 (0:Fin 1))
  have hreq:Continuous req:=by
    apply continuous_pi
    intro i
    exact continuous_const.max (continuous_const.min ((hscale.add ha).sub (hscale.pow 3)))
  have hB':Function.Injective B.mulVecLin:=by
    intro x y hh
    apply hB
    simpa only [Matrix.mulVecLin_apply] using hh
  have hbox:∀ i,sevenCentralLo r s0 i<sevenCentralHi r s1 i:=by
    intro i
    refine @Fin.addCases 36 1 (fun i=>sevenCentralLo r s0 i<sevenCentralHi r s1 i) ?_ ?_ i
    · intro j
      simp only [sevenCentralLo,sevenCentralHi,pack,Fin.addCases_left]
      linarith [hr j]
    · intro j
      simpa only [sevenCentralLo,sevenCentralHi,pack,Fin.addCases_right] using hs
  have hcont:Continuous (jointStep B.mulVecLin f req):=by
    apply continuous_pi
    intro i
    refine @Fin.addCases 36 1 (fun i=>Continuous (fun w=>jointStep B.mulVecLin f req w i)) ?_ ?_ i
    · intro j
      simp only [jointStep,pack,Fin.addCases_left,Pi.sub_apply,Matrix.mulVecLin_apply]
      change Continuous (fun w:SevenCentralJoin=>w (Fin.castAdd 1 j)-
        ∑ k:Fin 36,B j k*f w k)
      exact (continuous_apply _).sub (continuous_finsetSum Finset.univ
        (f:=fun k w=>B j k*f w k) fun k _=>continuous_const.mul ((continuous_pi_iff.mp hf) k))
    · intro j
      simp only [jointStep,pack,Fin.addCases_right]
      exact (continuous_pi_iff.mp hreq) j
  have hmap:MapsTo (jointStep B.mulVecLin f req)
      (RealBox (sevenCentralLo r s0) (sevenCentralHi r s1))
      (RealBox (sevenCentralLo r s0) (sevenCentralHi r s1)):=by
    intro w hw
    constructor
    · intro i
      refine @Fin.addCases 36 1 (fun i=>sevenCentralLo r s0 i≤jointStep B.mulVecLin f req w i) ?_ ?_ i
      · intro j
        simp only [sevenCentralLo,jointStep,pack,Fin.addCases_left,Pi.sub_apply,Matrix.mulVecLin_apply]
        exact (abs_lt.mp (hrows w hw j)).1.le
      · intro j
        simp only [sevenCentralLo,jointStep,pack,Fin.addCases_right,req]
        exact (sevenCentralClip_mem _ _ _ hs.le).1
    · intro i
      refine @Fin.addCases 36 1 (fun i=>jointStep B.mulVecLin f req w i≤sevenCentralHi r s1 i) ?_ ?_ i
      · intro j
        simp only [sevenCentralHi,jointStep,pack,Fin.addCases_left,Pi.sub_apply,Matrix.mulVecLin_apply]
        exact (abs_lt.mp (hrows w hw j)).2.le
      · intro j
        simp only [sevenCentralHi,jointStep,pack,Fin.addCases_right,req]
        exact (sevenCentralClip_mem _ _ _ hs.le).2
  obtain ⟨w,hw,hf0,hfix⟩:=joint_residual_exists hbox B.mulVecLin hB' f req hcont hmap
  have hfix0:sevenCentralClip s0 s1 (sevenCentralScaleCoord w+a w-sevenCentralScaleCoord w^3)=sevenCentralScaleCoord w:=
    (congrFun hfix (0:Fin 1)).symm
  refine ⟨w,hw,hf0,?_⟩
  exact sevenCentralClip_fixed hs
    (fun he=>by rw [he];exact hlo w hw he)
    (fun he=>by rw [he];exact hhi w hw he) hfix0

#print axioms sevenCentralClip_fixed
#print axioms sevenCentralJointExists
end
end ChapterSixVolume
end

-- SevenConeMaskedConsumers.lean
section
namespace ChapterSixVolume
noncomputable section

variable {ι κ:Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]

/-- Guard sign is retained in the actual signed Taylor model. The omitted
Hessian norm belongs in maskedOtherNorm; it is not discarded. -/
theorem masked_eval_pos_guard {M:Finset (ι×ι)} {D:DyadicJet ι κ} {rest S:ℤ}
    {x:TaylorModel ι κ} (hS:0<S) (h:MaskedSound M D rest S x) (v:ι→ℝ) (u:κ→ℝ)
    (hv:∀i,|v i|≤1) (hu:∀k,|u k|≤1)
    (hg:D.normA+maskedOtherNorm M D rest<D.c.lo):0<x.eval v u:=by
  have hs:0<(S:ℝ):=by exact_mod_cast hS
  have hl:((D.c.lo:ℤ):ℝ)/S≤x.c:=(div_le_iff₀ hs).mpr (by simpa [mul_comm] using h.1.1)
  have ha:=masked_normA_sound hS h
  have hb:=masked_otherNorm_sound hS h
  have hlA:=x.abs_linear v hv
  have hlB:=x.abs_other v u hv hu
  have hgg:((D.normA:ℝ)/S+(maskedOtherNorm M D rest:ℝ)/S)<(D.c.lo:ℝ)/S:=by
    rw [←add_div]
    apply div_lt_div_of_pos_right _ hs
    exact_mod_cast hg
  unfold TaylorModel.eval
  linarith [(neg_abs_le (x.linear v)),(neg_abs_le (x.quadratic v+x.tails u))]

theorem masked_eval_neg_guard {M:Finset (ι×ι)} {D:DyadicJet ι κ} {rest S:ℤ}
    {x:TaylorModel ι κ} (hS:0<S) (h:MaskedSound M D rest S x) (v:ι→ℝ) (u:κ→ℝ)
    (hv:∀i,|v i|≤1) (hu:∀k,|u k|≤1)
    (hg:D.c.hi< -(D.normA+maskedOtherNorm M D rest)):x.eval v u<0:=by
  have hs:0<(S:ℝ):=by exact_mod_cast hS
  have hl:x.c≤(D.c.hi:ℝ)/S:=(le_div_iff₀ hs).mpr (by simpa [mul_comm] using h.1.2)
  have ha:=masked_normA_sound hS h
  have hb:=masked_otherNorm_sound hS h
  have hlA:=x.abs_linear v hv
  have hlB:=x.abs_other v u hv hu
  have hgg:(D.c.hi:ℝ)/S< -((D.normA:ℝ)/S+(maskedOtherNorm M D rest:ℝ)/S):=by
    rw [←add_div,←neg_div]
    apply div_lt_div_of_pos_right _ hs
    exact_mod_cast hg
  unfold TaylorModel.eval
  linarith [(le_abs_self (x.linear v)),(le_abs_self (x.quadratic v+x.tails u))]

theorem masked_eval_ne_zero_guard {M:Finset (ι×ι)} {D:DyadicJet ι κ} {rest S:ℤ}
    {x:TaylorModel ι κ} (hS:0<S) (h:MaskedSound M D rest S x) (v:ι→ℝ) (u:κ→ℝ)
    (hv:∀i,|v i|≤1) (hu:∀k,|u k|≤1)
    (hg:D.normA+maskedOtherNorm M D rest<D.c.lo∨D.c.hi< -(D.normA+maskedOtherNorm M D rest)):
    x.eval v u≠0:=by
  rcases hg with ha|hb
  · exact (masked_eval_pos_guard hS h v u hv hu ha).ne'
  · exact (masked_eval_neg_guard hS h v u hv hu hb).ne

/-- The actual signed normalized rows returned by a numeric checker
are precisely the interval-box hypotheses of SevenConeCheckedJoint.
The dependent right coordinates are unchanged by this reparameterization. -/
theorem sevenConeBox_rows_from_normalized (d:SevenConeBoxData)
    (hr:∀ i,0<d.r i) (he:∀ j,0<d.e j)
    (hn:∀ v:SevenConeJoin,(∀ j,|v j|≤1)→∀ i:Fin 36,
      |(d.B0.mulVec (sevenConeBoxRoot d (sevenConeNormalizedPoint d v))) i-
        d.r i*leftPart (m:=36) (n:=38) v i|<d.r i):
    ∀ w∈RealBox (sevenConeBoxLo d) (sevenConeBoxHi d),∀ i:Fin 36,
      |leftPart (m:=36) (n:=38) w i-(d.B0.mulVec (sevenConeBoxRoot d w)) i|<d.r i:=by
  intro w hw i
  obtain ⟨v,hv,rfl⟩:=sevenConeBox_normalize_exists d hr he w hw
  rw [abs_sub_comm]
  simp only [sevenConeNormalizedPoint,left_pack]
  exact hn v hv i

theorem sevenConeBox_guard_from_normalized (d:SevenConeBoxData)
    (hr:∀ i,0<d.r i) (he:∀ j,0<d.e j)
    (hn:∀ v:SevenConeJoin,(∀ j,|v j|≤1)→
      evalGraphReal sevenConeOps (sevenConeBoxInput d (sevenConeNormalizedPoint d v))
        (sevenConeEnds[36]!)≠0):
    ∀ w∈RealBox (sevenConeBoxLo d) (sevenConeBoxHi d),
      evalGraphReal sevenConeOps (sevenConeBoxInput d w) (sevenConeEnds[36]!)≠0:=by
  intro w hw
  obtain ⟨v,hv,rfl⟩:=sevenConeBox_normalize_exists d hr he w hw
  exact hn v hv

#print axioms masked_eval_ne_zero_guard
#print axioms sevenConeBox_rows_from_normalized
#print axioms sevenConeBox_guard_from_normalized
end
end ChapterSixVolume
end

-- SevenCertifiedGoodJointMember.lean
section
open MeasureTheory Set
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 40000
set_option maxRecDepth 256
attribute [local irreducible] originalPrefixBad37 originalHighT originalHighK originalHighGamma originalHighDelta physicalSampleRadius physicalSampleShift physicalSampleDirection sevenTGrid sevenKGrid

theorem originalPhysicalCellGood_mem (R c:ℝ) (z:Fin 37→ℝ) (n k:ℕ) (u:Fin 2→ℝ) :
    u∈originalPhysicalCellGood R c z n k ↔
    originalHighT R u∈Ioc (sevenTGrid n) (sevenTGrid (n+1)) ∧
    originalHighK R c u∈Ioc (sevenKGrid k) (sevenKGrid (k+1)) ∧
    z∉originalPrefixBad37 (n+1) k (originalHighGamma R u) (originalHighDelta R c u) := by
  rfl

theorem samplePrefixMap_gamma (a:Fin 37) (b:Bool) (p:SevenPhysicalSample) :
    (samplePrefixMap a b p).1.1=sampleHighGamma a p := rfl

theorem samplePrefixMap_delta (a:Fin 37) (b:Bool) (p:SevenPhysicalSample) :
    (samplePrefixMap a b p).1.2=sampleHighDelta a b p := rfl

theorem samplePrefixMap_direction (a:Fin 37) (b:Bool) (p:SevenPhysicalSample) :
    (samplePrefixMap a b p).2=physicalSampleDirection a b p := rfl

theorem samplePrefixBad_mem_map (a:Fin 37) (b:Bool) (n k:ℕ) (p:SevenPhysicalSample) :
    p∈samplePrefixBad a b n k ↔ (samplePrefixMap a b p).2∈
      originalPrefixBad37 (n+1) k (samplePrefixMap a b p).1.1 (samplePrefixMap a b p).1.2 := by
  unfold samplePrefixBad
  simp only [Set.mem_preimage,Set.mem_ofPred_eq]

theorem samplePrefixBad_mem (a:Fin 37) (b:Bool) (n k:ℕ) (p:SevenPhysicalSample) :
    p∈samplePrefixBad a b n k ↔ physicalSampleDirection a b p∈
      originalPrefixBad37 (n+1) k (sampleHighGamma a p) (sampleHighDelta a b p) := by
  rw [samplePrefixBad_mem_map, samplePrefixMap_gamma, samplePrefixMap_delta, samplePrefixMap_direction]

theorem sampleHighT_read (a:Fin 37) (p:SevenPhysicalSample) :
    sampleHighT a p=originalHighT (physicalSampleRadius a p) p.2 := rfl
theorem sampleHighK_read (a:Fin 37) (b:Bool) (p:SevenPhysicalSample) :
    sampleHighK a b p=originalHighK (physicalSampleRadius a p) (physicalSampleShift a b p) p.2 := rfl
theorem sampleHighGamma_read (a:Fin 37) (p:SevenPhysicalSample) :
    sampleHighGamma a p=originalHighGamma (physicalSampleRadius a p) p.2 := rfl
theorem sampleHighDelta_read (a:Fin 37) (b:Bool) (p:SevenPhysicalSample) :
    sampleHighDelta a b p=originalHighDelta (physicalSampleRadius a p) (physicalSampleShift a b p) p.2 := rfl

#print axioms originalPhysicalCellGood_mem
#print axioms samplePrefixBad_mem
#print axioms sampleHighDelta_read
end
end ChapterSixVolume
end

-- SevenCertifiedPhysicalInverse.lean
section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 2100000
theorem originalHigh_inverse_chart (R c sγ sΔ t κ:ℝ) (hR:0<R)
    (hγ:|sγ|=1) (hΔ:|sΔ|=1) (ht:0<t) (hk:0≤κ) :
    let u:=sevenTKChart R c sγ sΔ ![t,κ]
    originalHighT R u=t ∧ originalHighK R c u=κ ∧
      originalHighGamma R u=sγ*t^2 ∧ originalHighDelta R c u=sΔ*t*κ := by
  let u:=sevenTKChart R c sγ sΔ ![t,κ]
  have hu₀:u 0=sγ*R^3*t^2:=rfl
  have hu₁:u 1=c*sγ*R^3*t^2+sΔ*R^5*t*κ:=rfl
  have hsub:u 1-c*u 0=sΔ*R^5*t*κ:=by rw [hu₀,hu₁];ring
  have ht':originalHighT R u=t := by
    unfold originalHighT
    rw [hu₀,abs_mul,abs_mul,hγ,one_mul,abs_of_nonneg (pow_nonneg hR.le _),abs_of_nonneg (sq_nonneg t)]
    rw [show R^3*t^2/R^3=t^2 by field_simp [hR.ne'],Real.sqrt_sq_eq_abs,abs_of_nonneg ht.le]
  have hk':originalHighK R c u=κ := by
    unfold originalHighK
    rw [hsub,ht',abs_mul,abs_mul,abs_mul,hΔ,one_mul,abs_of_nonneg (pow_nonneg hR.le _),abs_of_nonneg ht.le,abs_of_nonneg hk]
    field_simp [hR.ne',ht.ne']
  refine ⟨ht',hk',?_,?_⟩
  · change u 0 / R^3 = _
    rw [hu₀]
    field_simp [hR.ne']
  · change (u 1 - c*u 0) / R^5 = _
    rw [hsub]
    field_simp [hR.ne']


#print axioms originalHigh_inverse_chart
end
end ChapterSixVolume
end

-- SevenConeGuardAffine.lean
section
namespace ChapterSixVolume
noncomputable section

/-- Exact simplification of the original guard at the actual pinned
cone node101. No interval Hessian is needed for this polynomial. -/
theorem sevenConeGuard_formula (x v:ℕ→ℝ) (hg:GraphRealizes sevenConeOps x v):
    v (sevenConeEnds[36]!)=(7/9:ℝ)*x 0*(11*x 4-2)+x 5/4:=by
  rw [sevenConeGuardActual x v hg]
  norm_num [g7,sevenW,sevenD,sevenE]
  ring

theorem sevenConeGuard_pos_of_input (x v:ℕ→ℝ) (hg:GraphRealizes sevenConeOps x v)
    (h0:0<x 0) (h4:(2/11:ℝ)<x 4) (h5:0<x 5):
    0<v (sevenConeEnds[36]!):=by
  rw [sevenConeGuard_formula x v hg]
  have h4':0<11*x 4-2:=by linarith
  positivity

/-- The original actual joint-box guard follows from only three scalar
affine width inequalities; the signed remainder graph stays necessary
for the 36 Brouwer residual rows, not for this guard. -/
theorem sevenConeBoxGuard_affine (d:SevenConeBoxData)
    (h0:sevenConePointWidth d 0<d.x0 0)
    (h4:(2/11:ℝ)+sevenConePointWidth d 4<d.x0 4)
    (h5:sevenConePointWidth d 5<d.x0 5)
    (w:SevenConeJoin) (hw:w∈RealBox (sevenConeBoxLo d) (sevenConeBoxHi d)):
    0<evalGraphReal sevenConeOps (sevenConeBoxInput d w) (sevenConeEnds[36]!):=by
  have hx0 := (abs_le.mp (sevenConePoint_width d w hw (0:Fin 37))).1
  have hx4 := (abs_le.mp (sevenConePoint_width d w hw (4:Fin 37))).1
  have hx5 := (abs_le.mp (sevenConePoint_width d w hw (5:Fin 37))).1
  apply sevenConeGuard_pos_of_input (sevenConeBoxInput d w) _
    (evalGraphReal_realizes sevenConeOps (sevenConeBoxInput d w) sevenConeGraphTopological)
  · change 0<sevenConePoint d w (0:Fin 37)
    linarith
  · change (2/11:ℝ)<sevenConePoint d w (4:Fin 37)
    linarith
  · change 0<sevenConePoint d w (5:Fin 37)
    linarith

#print axioms sevenConeGuard_formula
#print axioms sevenConeBoxGuard_affine
end
end ChapterSixVolume
end
