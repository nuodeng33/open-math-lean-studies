module
public import Ch4Geom.M046
public import Ch4Geom.M042
public import Ch4Geom.M028
public import Ch4Geom.M052
public import Ch4Geom.M044

-- Source BDivisorActualRelativeLocalImage
section PhysicalPart1
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Polynomial Matrix Filter Topology Metric
noncomputable section
set_option maxHeartbeats 900000

def divisor24Center : Seam24 :=
  seamPack divisorCenterPrefix 0 0 1 0 divisorCenterL 0 divisorCenterW

def divisor24RawPrefix (n:Fin 25→ℝ) : Fin 8→ℝ :=
  let p:=centeredPrefixOfNorm n
  ![p.h,p.B,p.chi,p.d0,p.f,p.t6,p.t5,p.t3]

def divisor24RawCoords (n:Fin 25→ℝ) : Seam24 :=
  seamPack (divisor24RawPrefix n) (centeredBRho n) (centeredT4 n+n 14)
    (centeredT2 n+n 13) (n 12) ![n 11,n 10,n 9] (centeredB_Ucoeff n) (centeredB_Wcoeff n)

theorem divisor24RawPrefix_exact (n:Fin 25→ℝ):
    prefixCoords (divisor24RawPrefix n)=centeredPrefixOfNorm n:=by
  unfold divisor24RawPrefix
  generalize centeredPrefixOfNorm n=p
  cases p;rfl

theorem divisor24RawCoords_exact (n:Fin 25→ℝ) (h0:n 0=0):
    divisor24Proj (divisor24RawCoords n)=normProj25 .product20 n := by
  unfold divisor24RawCoords divisor24Proj
  rw [seamPack_prefix,divisor24RawPrefix_exact,seamPack_v,seamPack_u,seamPack_w]
  exact divisorFiniteProj_norm_actual n h0

theorem divisor24Center_exact :
    divisor24Proj divisor24Center=divisorRealCenter := by
  unfold divisor24Proj divisor24Center divisorRealCenter
  rw [seamPack_prefix,seamPack_v,seamPack_u,seamPack_w]
  rfl

/-- TRUE all-coordinate actual recovery: the original centered raw
B projectors approaching this actual divisor point force their full
24 literal polynomial parameters to the unique center coordinates.
No compactness or boundedness of the raw gate parameters is assumed. -/
theorem divisor24RawCoords_tendsto (n:ℕ→Fin 25→ℝ) (h0:∀ k,n k 0=0)
    (hP:Tendsto (fun k=>normProj25 .product20 (n k)) atTop (𝓝 divisorRealCenter)):
    Tendsto (fun k=>divisor24RawCoords (n k)) atTop (𝓝 divisor24Center) := by
  let p:ℕ→Fin 8→ℝ:=fun k=>divisor24RawPrefix (n k)
  let ρ:ℕ→ℝ:=fun k=>centeredBRho (n k)
  let a:ℕ→ℝ:=fun k=>centeredT4 (n k)+n k 14
  let s:ℕ→ℝ:=fun k=>centeredT2 (n k)+n k 13
  let x:ℕ→ℝ:=fun k=>n k 12
  let l:ℕ→Fin 3→ℝ:=fun k=>![n k 11,n k 10,n k 9]
  let u:ℕ→Fin 5→ℝ:=fun k=>centeredB_Ucoeff (n k)
  let w:ℕ→Fin 4→ℝ:=fun k=>centeredB_Wcoeff (n k)
  have ht:Tendsto (fun k=>divisorFiniteProj (prefixCoords (p k)) (ρ k) (a k) (s k) (x k) (l k) (u k) (w k))
      atTop (𝓝 divisorRealCenter):=by
    apply hP.congr
    intro k
    rw [show prefixCoords (p k)=centeredPrefixOfNorm (n k) from divisor24RawPrefix_exact (n k)]
    exact (divisorFiniteProj_norm_actual (n k) (h0 k)).symm
  obtain ⟨hp,hρ,ha,hs,hx,hl⟩:=divisorActualProjectionFifth_tendsto p ρ a s x l u w ht
  have hW:=divisorActualProjectionW_tendsto p ρ a s x l u w ht
  have hU:=divisorActualProjectionU_tendsto p ρ a s x l u w ht
  change Tendsto (fun k=>seamPack (p k) (ρ k) (a k) (s k) (x k) (l k) (u k) (w k))
    atTop (𝓝 (seamPack divisorCenterPrefix 0 0 1 0 divisorCenterL 0 divisorCenterW))
  apply tendsto_pi_nhds.mpr
  intro i;fin_cases i
  · change Tendsto (fun k=>p k 0) atTop (𝓝 (divisorCenterPrefix 0)); exact (continuous_apply 0).continuousAt.tendsto.comp hp
  · change Tendsto (fun k=>p k 1) atTop (𝓝 (divisorCenterPrefix 1)); exact (continuous_apply 1).continuousAt.tendsto.comp hp
  · change Tendsto (fun k=>p k 2) atTop (𝓝 (divisorCenterPrefix 2)); exact (continuous_apply 2).continuousAt.tendsto.comp hp
  · change Tendsto (fun k=>p k 3) atTop (𝓝 (divisorCenterPrefix 3)); exact (continuous_apply 3).continuousAt.tendsto.comp hp
  · change Tendsto (fun k=>p k 4) atTop (𝓝 (divisorCenterPrefix 4)); exact (continuous_apply 4).continuousAt.tendsto.comp hp
  · change Tendsto (fun k=>p k 5) atTop (𝓝 (divisorCenterPrefix 5)); exact (continuous_apply 5).continuousAt.tendsto.comp hp
  · change Tendsto (fun k=>p k 6) atTop (𝓝 (divisorCenterPrefix 6)); exact (continuous_apply 6).continuousAt.tendsto.comp hp
  · change Tendsto (fun k=>p k 7) atTop (𝓝 (divisorCenterPrefix 7)); exact (continuous_apply 7).continuousAt.tendsto.comp hp
  · exact hρ
  · exact ha
  · exact hs
  · exact hx
  · change Tendsto (fun k=>l k 0) atTop (𝓝 (divisorCenterL 0)); exact (continuous_apply 0).continuousAt.tendsto.comp hl
  · change Tendsto (fun k=>l k 1) atTop (𝓝 (divisorCenterL 1)); exact (continuous_apply 1).continuousAt.tendsto.comp hl
  · change Tendsto (fun k=>l k 2) atTop (𝓝 (divisorCenterL 2)); exact (continuous_apply 2).continuousAt.tendsto.comp hl
  · change Tendsto (fun k=>u k 0) atTop (𝓝 (0:ℝ)); exact (continuous_apply (0:Fin 5)).continuousAt.tendsto.comp hU
  · change Tendsto (fun k=>u k 1) atTop (𝓝 (0:ℝ)); exact (continuous_apply (1:Fin 5)).continuousAt.tendsto.comp hU
  · change Tendsto (fun k=>u k 2) atTop (𝓝 (0:ℝ)); exact (continuous_apply (2:Fin 5)).continuousAt.tendsto.comp hU
  · change Tendsto (fun k=>u k 3) atTop (𝓝 (0:ℝ)); exact (continuous_apply (3:Fin 5)).continuousAt.tendsto.comp hU
  · change Tendsto (fun k=>u k 4) atTop (𝓝 (0:ℝ)); exact (continuous_apply (4:Fin 5)).continuousAt.tendsto.comp hU
  · change Tendsto (fun k=>w k 0) atTop (𝓝 (divisorCenterW 0)); exact (continuous_apply 0).continuousAt.tendsto.comp hW
  · change Tendsto (fun k=>w k 1) atTop (𝓝 (divisorCenterW 1)); exact (continuous_apply 1).continuousAt.tendsto.comp hW
  · change Tendsto (fun k=>w k 2) atTop (𝓝 (divisorCenterW 2)); exact (continuous_apply 2).continuousAt.tendsto.comp hW
  · change Tendsto (fun k=>w k 3) atTop (𝓝 (divisorCenterW 3)); exact (continuous_apply 3).continuousAt.tendsto.comp hW

def divisorCenteredRaw : Set Mat33 := {P | ∃ n:Fin 25→ℝ,n 0=0 ∧ normProj25 .product20 n=P}
def divisorCenteredOrdinary : Set Mat33 := {P | P∈BOrdinary ∧ bProjectorCenter P=0}

theorem divisor24Proj_ordinary_center (a:Seam24):
    divisor24Proj a∈divisorCenteredOrdinary := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · exact divisorFiniteProj_closure _ _ _ _ _ _ _ _
  · exact divisorFiniteProj_pivotDet _ _ _ _ _ _ _ _
  · exact (divisorFinite_prefix_readout _ _ _ _ _ _ _ _).1

theorem divisorCenteredOrdinary_mem_closure_raw {P:Mat33}
    (hP:P∈divisorCenteredOrdinary) : P∈closure divisorCenteredRaw := by
  obtain ⟨n,hn,hlim⟩:=centered_actual_B_dense hP.1 hP.2
  have he:∃ᶠ k in atTop,normProj25 .product20 (n k)∈divisorCenteredRaw:=
    (Filter.Eventually.of_forall (fun k=>⟨n k,hn k,rfl⟩)).frequently
  exact mem_closure_of_frequently_of_tendsto he hlim

/-- The true relative neighborhood of the centered actual original B
closure is precisely the local image of the actual literal polynomial
family at the genuine D0=0 point. This establishes local surjectivity,
not just continuity of the parametrization. -/
theorem divisor24RelativeLocalImage (r:ℝ) (hr:0<r):
    ∃ δ>0, divisorCenteredOrdinary ∩ ball divisorRealCenter δ =
      (divisor24Proj '' closedBall divisor24Center r) ∩ ball divisorRealCenter δ := by
  let H:=closedBall divisor24Center r
  have hcompact:IsCompact H:=isCompact_closedBall _ _
  have hreal:divisor24Proj '' H⊆closure divisorCenteredRaw:=by
    rintro _ ⟨a,ha,rfl⟩
    exact divisorCenteredOrdinary_mem_closure_raw (divisor24Proj_ordinary_center a)
  have hseq:∀ y:ℕ→Mat33,(∀ n,y n∈divisorCenteredRaw)→Tendsto y atTop (𝓝 divisorRealCenter)→
      ∀ᶠ n in atTop,y n∈divisor24Proj '' H := by
    intro y hy hlim
    choose n hn hen using hy
    have ht:Tendsto (fun k=>normProj25 .product20 (n k)) atTop (𝓝 divisorRealCenter):=
      hlim.congr (fun k=>(hen k).symm)
    have hCoord:=divisor24RawCoords_tendsto n hn ht
    have hclose:=Metric.tendsto_nhds.mp hCoord r hr
    filter_upwards [hclose] with k hk
    exact ⟨divisor24RawCoords (n k),le_of_lt hk,(divisor24RawCoords_exact (n k) (hn k)).trans (hen k)⟩
  obtain ⟨δ,hδ,he⟩:=local_half_image_of_seq divisorCenteredRaw H divisor24Proj divisorRealCenter
    hcompact continuous_divisor24Proj.continuousOn hreal hseq
  refine ⟨δ,hδ,Set.Subset.antisymm ?_ ?_⟩
  · intro P hP
    rw [←he]
    exact ⟨divisorCenteredOrdinary_mem_closure_raw hP.1,hP.2⟩
  · rintro P ⟨⟨a,ha,rfl⟩,hP⟩
    exact ⟨divisor24Proj_ordinary_center a,hP⟩

#print axioms divisor24RawCoords_tendsto
#print axioms divisor24RelativeLocalImage
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart1

-- Source BDivisorFifthLocalInjective
section PhysicalPart2
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Polynomial Matrix Filter Topology
noncomputable section
set_option maxHeartbeats 800000

def divisorObsCubicA (z:DivisorFifthInput):ℝ:=
  divisorObsK z 1*divisorObsA z 0-divisorObsK z 0*divisorObsA z 1
def divisorObsCubicB (z:DivisorFifthInput):ℝ:=
  divisorObsK z 1*divisorObsB z 0-divisorObsK z 0*divisorObsB z 1
def divisorObsCubicC (z:DivisorFifthInput):ℝ:=
  divisorObsK z 1*divisorObsC z 0-divisorObsK z 0*divisorObsC z 1

def divisorObsGuard (z:DivisorFifthInput):Prop:=
  divisorObsK z 1≠0 ∧ divisorObsCubicA z< -(1/2) ∧
    |divisorObsCubicB z|<1/2 ∧ divisorObsCubicC z< -(1/2)

theorem divisorObsGuard_open : IsOpen {z:DivisorFifthInput|divisorObsGuard z} := by
  have hk:Continuous divisorObsK:=continuous_iff_continuousAt.mpr fun z=>(divisorObs_continuousAt z).2.2.2
  have ha:Continuous divisorObsA:=continuous_iff_continuousAt.mpr fun z=>(divisorObsCoeffs_continuousAt z).1
  have hb:Continuous divisorObsB:=continuous_iff_continuousAt.mpr fun z=>(divisorObsCoeffs_continuousAt z).2.1
  have hc:Continuous divisorObsC:=continuous_iff_continuousAt.mpr fun z=>(divisorObsCoeffs_continuousAt z).2.2
  have hk' (i:Fin 3):Continuous (fun z=>divisorObsK z i):=(continuous_apply i).comp hk
  have ha' (i:Fin 3):Continuous (fun z=>divisorObsA z i):=(continuous_apply i).comp ha
  have hb' (i:Fin 3):Continuous (fun z=>divisorObsB z i):=(continuous_apply i).comp hb
  have hc' (i:Fin 3):Continuous (fun z=>divisorObsC z i):=(continuous_apply i).comp hc
  have hA:Continuous divisorObsCubicA:=((hk' 1).mul (ha' 0)).sub ((hk' 0).mul (ha' 1))
  have hB:Continuous divisorObsCubicB:=((hk' 1).mul (hb' 0)).sub ((hk' 0).mul (hb' 1))
  have hC:Continuous divisorObsCubicC:=((hk' 1).mul (hc' 0)).sub ((hk' 0).mul (hc' 1))
  exact (isOpen_ne_fun (hk' 1) continuous_const).inter
    ((isOpen_lt hA continuous_const).inter
      ((isOpen_lt (continuous_abs.comp hB) continuous_const).inter (isOpen_lt hC continuous_const)))

theorem divisorObsGuard_center (z:DivisorFifthInput)
    (hp:z.1=divisorCenterPrefix) (q:ℝ[X]) (hq:q∈V_sub (prefixCoords z.1))
    (hP:vecPoly32 z.2=M_B_poly (prefixCoords z.1) 0 (eplusPoly 0 1 0) X+q):
    divisorObsGuard z := by
  obtain ⟨hK,hA,hB,hC,_⟩:=divisorCenter_observations z hp q hq hP
  unfold divisorObsGuard divisorObsCubicA divisorObsCubicB divisorObsCubicC
  rw [hK,hA,hB,hC]
  norm_num

/-- Actual two-row elimination gives the identical cubic observation
for every finite original fifth-factor representation of the same
physical canonical column; its slope is strictly negative on the
true open sample guard. -/
theorem divisorFifth_representations_unique
    (z:DivisorFifthInput) (hg:divisorObsGuard z)
    (ρ a s x ρ' a' s' x':ℝ) (l l':Fin 3→ℝ)
    (q q':ℝ[X]) (hq:q∈V_sub (prefixCoords z.1)) (hq':q'∈V_sub (prefixCoords z.1))
    (hP:vecPoly32 z.2=M_B_poly (prefixCoords z.1) ρ (eplusPoly a s x)
      (eplusPoly (l 0) (l 1) (l 2))+q)
    (hP':vecPoly32 z.2=M_B_poly (prefixCoords z.1) ρ' (eplusPoly a' s' x')
      (eplusPoly (l' 0) (l' 1) (l' 2))+q'):
    ρ=ρ' ∧ a=a' ∧ s=s' ∧ x=x' ∧ l=l' := by
  let p:=prefixCoords z.1
  let d:=divisorC ρ a l
  let d':=divisorC ρ' a' l'
  obtain ⟨hL,hW,hR⟩:=divisorObs_exact_actual z ρ a s x l q hq hP
  obtain ⟨hL',hW',hR'⟩:=divisorObs_exact_actual z ρ' a' s' x' l' q' hq' hP'
  have hscalar (r e:ℝ) (h:divisorObsResidual z=
      e • divisorObsK z+(e*r) • ![0,0,p.D0_drop]+r^3 • divisorObsA z+
      r^2 • divisorObsB z+r • divisorObsC z) :
      ∀ i:Fin 2, divisorObsResidual z (Fin.castLE (by decide : 2≤3) i)=
        e*divisorObsK z (Fin.castLE (by decide : 2≤3) i)+
        divisorObsA z (Fin.castLE (by decide : 2≤3) i)*r^3+
        divisorObsB z (Fin.castLE (by decide : 2≤3) i)*r^2+
        divisorObsC z (Fin.castLE (by decide : 2≤3) i)*r := by
    intro i
    fin_cases i
    · have hh:=congrFun h (0:Fin 3)
      change divisorObsResidual z 0=e*divisorObsK z 0+(e*r)*0+r^3*divisorObsA z 0+
        r^2*divisorObsB z 0+r*divisorObsC z 0 at hh
      change divisorObsResidual z 0=e*divisorObsK z 0+divisorObsA z 0*r^3+
        divisorObsB z 0*r^2+divisorObsC z 0*r
      rw [hh];ring
    · have hh:=congrFun h (1:Fin 3)
      change divisorObsResidual z 1=e*divisorObsK z 1+(e*r)*0+r^3*divisorObsA z 1+
        r^2*divisorObsB z 1+r*divisorObsC z 1 at hh
      change divisorObsResidual z 1=e*divisorObsK z 1+divisorObsA z 1*r^3+
        divisorObsB z 1*r^2+divisorObsC z 1*r
      rw [hh];ring
  have he0:=hscalar ρ d hR 0
  have he1:=hscalar ρ d hR 1
  have he0':=hscalar ρ' d' hR' 0
  have he1':=hscalar ρ' d' hR' 1
  change divisorObsResidual z 0=d*divisorObsK z 0+divisorObsA z 0*ρ^3+
    divisorObsB z 0*ρ^2+divisorObsC z 0*ρ at he0
  change divisorObsResidual z 1=d*divisorObsK z 1+divisorObsA z 1*ρ^3+
    divisorObsB z 1*ρ^2+divisorObsC z 1*ρ at he1
  change divisorObsResidual z 0=d'*divisorObsK z 0+divisorObsA z 0*ρ'^3+
    divisorObsB z 0*ρ'^2+divisorObsC z 0*ρ' at he0'
  change divisorObsResidual z 1=d'*divisorObsK z 1+divisorObsA z 1*ρ'^3+
    divisorObsB z 1*ρ'^2+divisorObsC z 1*ρ' at he1'
  have he:divisorObsCubicA z*ρ^3+divisorObsCubicB z*ρ^2+divisorObsCubicC z*ρ=
      divisorObsCubicA z*ρ'^3+divisorObsCubicB z*ρ'^2+divisorObsCubicC z*ρ':=by
    unfold divisorObsCubicA divisorObsCubicB divisorObsCubicC
    linear_combination divisorObsK z 1*(he0'-he0)-divisorObsK z 0*(he1'-he1)
  have hbound:=bDivisorCubic_inverse_bound (divisorObsCubicA z) (divisorObsCubicB z)
    (divisorObsCubicC z) ρ ρ' hg.2.1.le hg.2.2.1.le hg.2.2.2.le
  rw [he,sub_self,abs_zero,mul_zero] at hbound
  have hρ:ρ=ρ':=sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hbound (abs_nonneg _)))
  have hd:d=d':=by
    rw [hρ] at he1
    have heq:(d-d')*divisorObsK z 1=0:=by linear_combination he1'-he1
    exact sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_right hg.1)
  have hLq:=hL.symm.trans hL'
  rw [hρ] at hLq
  have hl:l=l':=by
    funext i
    have hh:=congrFun hLq i
    fin_cases i
    · change l 0+ρ'=l' 0+ρ' at hh
      change l 0=l' 0
      exact add_right_cancel hh
    · change l 1+ρ'*(p.h-p.delta)=l' 1+ρ'*(p.h-p.delta) at hh
      change l 1=l' 1
      exact add_right_cancel hh
    · change l 2+ρ'*(p.B-p.eps)=l' 2+ρ'*(p.B-p.eps) at hh
      change l 2=l' 2
      exact add_right_cancel hh
  have ha:a=a':=by
    unfold d d' divisorC at hd
    rw [hρ,hl] at hd
    linarith
  have hWq:=hW.symm.trans hW'
  have hs':s=s':=by
    have hh:=congrFun hWq (0:Fin 2)
    change divisorW0S p ρ a s l=divisorW0S p ρ' a' s' l' at hh
    rw [hρ,ha,hl] at hh
    unfold divisorW0S at hh
    linarith
  have hx':x=x':=by
    have hh:=congrFun hWq (1:Fin 2)
    change divisorW0X p ρ a x l=divisorW0X p ρ' a' x' l' at hh
    rw [hρ,ha,hl] at hh
    unfold divisorW0X at hh
    linarith
  exact ⟨hρ,ha,hs',hx',hl⟩

#print axioms divisorObsGuard_open
#print axioms divisorFifth_representations_unique
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart2

-- Source BDivisorActualRelativeInjectivityCore
section PhysicalPart3
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Polynomial Matrix Filter Topology Metric
noncomputable section
set_option maxHeartbeats 900000

def divisor24PrefixVec (a:Seam24) : Fin 8→ℝ := fun i=>a (Fin.castLE (by decide:8≤24) i)

theorem divisor24PrefixVec_exact (a:Seam24):prefixCoords (divisor24PrefixVec a)=seam24Prefix a:=rfl

theorem divisor24Prefix_actual (a:Seam24):
    bProjectorPrefixCoords (divisor24Proj a)=divisor24PrefixVec a:=
  divisorLiteral_prefix_actual (divisor24PrefixVec a) (a 8) (a 9) (a 10) (a 11)
    (seam24V a) (seam24U a) (seam24W a)

def divisor24ReadData (P:Mat33):DivisorFifthInput:=(bProjectorPrefixCoords P,bCanonicalBasis P 6)
def divisor24MVec (a:Seam24):E32:=divisor24Basis a 6
def divisor24TplusW (a:Seam24):E32:=divisorActualTplusW (divisor24PrefixVec a) (seam24W a)
def divisor24UInput (a:Seam24):SeamMovingReadInput 5 7:=
  divisorActualUInput (divisor24PrefixVec a) (divisor24MVec a) (divisor24TplusW a) 0

def divisor24Guard (a:Seam24):Prop:=
  divisorObsGuard (divisor24ReadData (divisor24Proj a)) ∧
  K_drop (seam24Prefix a) (eplusPoly (seam24V a 0) (seam24V a 1) (seam24V a 2))≠0 ∧
  LinearIndependent ℝ (movingEdgeColumns (divisor24UInput a).1
    (divisor24UInput a).2.1 (divisor24UInput a).2.2.1)

theorem divisor24U_rank_exact (a:Seam24) :
    LinearIndependent ℝ (movingEdgeColumns (divisor24UInput a).1
      (divisor24UInput a).2.1 (divisor24UInput a).2.2.1) ↔
    LinearIndependent ℝ (movingEdgeColumns
      (genSeamOldFrame (seam24Prefix a) (genFiniteM (seam24Prefix a) (a 8) (a 9) (a 10) (a 11) (seam24V a)))
      (genSeamUFrame (seam24Prefix a))
      (polyToE32 (T_drop (seam24Prefix a)+genSeamW (seam24Prefix a) (seam24W a)))) := by
  unfold divisor24UInput divisorActualUInput divisor24MVec divisor24Basis divisorFiniteBasis divisor24TplusW
  change LinearIndependent ℝ (movingEdgeColumns
    (genSeamOldFrame (seam24Prefix a) (vecPoly32 (polyToE32 (genFiniteM (seam24Prefix a) (a 8) (a 9) (a 10) (a 11) (seam24V a)))))
      (genSeamUFrame (seam24Prefix a))
      (divisorActualTplusW (divisor24PrefixVec a) (seam24W a))) ↔ _
  rw [vecPoly32_polyToE32 (hasCap_mono (by decide : 20≤32) (genFiniteM_cap _ _ _ _ _ _).1),
    divisorActualTplusW_exact,divisor24PrefixVec_exact]

/-- The original literal chart has pointwise uniqueness on the actual
sample guard, as supplied by the true two-row cubic inverse and last
moving columns. No topology or injectivity premise is imported. -/
theorem divisor24Guard_inj : Set.InjOn divisor24Proj {a|divisor24Guard a} := by
  intro a ha b hb he
  let pa:=divisor24PrefixVec a
  let pb:=divisor24PrefixVec b
  let P:=divisor24Proj a
  have hp:pa=pb:=by
    change divisor24PrefixVec a=divisor24PrefixVec b
    rw [←divisor24Prefix_actual a,←divisor24Prefix_actual b,he]
  let z:DivisorFifthInput:=(pa,bCanonicalBasis P 6)
  have hgz:divisorObsGuard z:=by
    have hh:=ha.1
    unfold divisor24ReadData at hh
    rw [divisor24Prefix_actual a] at hh
    exact hh
  obtain ⟨q,hq,hZ⟩:=divisorLiteral_fifth_actual pa (a 8) (a 9) (a 10) (a 11)
    (seam24V a) (seam24U a) (seam24W a)
  obtain ⟨q',hq',hZ'⟩:=divisorLiteral_fifth_actual pb (b 8) (b 9) (b 10) (b 11)
    (seam24V b) (seam24U b) (seam24W b)
  have h5:vecPoly32 z.2=M_B_poly (prefixCoords pa) (a 8) (eplusPoly (a 9) (a 10) (a 11))
      (eplusPoly (seam24V a 0) (seam24V a 1) (seam24V a 2))+q:=hZ
  have h5':vecPoly32 (bCanonicalBasis (divisor24Proj b) 6)=
      M_B_poly (prefixCoords pb) (b 8) (eplusPoly (b 9) (b 10) (b 11))
      (eplusPoly (seam24V b 0) (seam24V b 1) (seam24V b 2))+q':=hZ'
  rw [←he,←hp] at h5'
  rw [←hp] at hq'
  obtain ⟨hρ,haa,hs,hx,hL⟩:=divisorFifth_representations_unique z hgz
    (a 8) (a 9) (a 10) (a 11) (b 8) (b 9) (b 10) (b 11)
    (seam24V a) (seam24V b) q q' hq hq' h5 h5'
  have hK:K_drop (prefixCoords pa) (eplusPoly (seam24V a 0) (seam24V a 1) (seam24V a 2))≠0:=ha.2.1
  have hK':K_drop (prefixCoords pb) (eplusPoly (seam24V b 0) (seam24V b 1) (seam24V b 2))≠0:=hb.2.1
  have hW:=divisorLiteral_W_read pa (a 8) (a 9) (a 10) (a 11) (seam24V a) (seam24U a) (seam24W a) hK
  have hW':=divisorLiteral_W_read pb (b 8) (b 9) (b 10) (b 11) (seam24V b) (seam24U b) (seam24W b) hK'
  change divisorWMovingRead pa (polyToE32 (genFiniteM (prefixCoords pa)
    (a 8) (a 9) (a 10) (a 11) (seam24V a))) (bCanonicalBasis (divisor24Proj a) 7)=seam24W a at hW
  change divisorWMovingRead pb (polyToE32 (genFiniteM (prefixCoords pb)
    (b 8) (b 9) (b 10) (b 11) (seam24V b))) (bCanonicalBasis (divisor24Proj b) 7)=seam24W b at hW'
  rw [hp,hρ,haa,hs,hx,hL,he] at hW
  have hw:seam24W a=seam24W b:=hW.symm.trans hW'
  have hFa:LinearIndependent ℝ (movingEdgeColumns
      (genSeamOldFrame (prefixCoords pa) (genFiniteM (prefixCoords pa) (a 8) (a 9) (a 10) (a 11) (seam24V a)))
      (genSeamUFrame (prefixCoords pa))
      (polyToE32 (T_drop (prefixCoords pa)+genSeamW (prefixCoords pa) (seam24W a)))) :=
    (divisor24U_rank_exact a).mp ha.2.2
  have hFb:LinearIndependent ℝ (movingEdgeColumns
      (genSeamOldFrame (prefixCoords pb) (genFiniteM (prefixCoords pb) (b 8) (b 9) (b 10) (b 11) (seam24V b)))
      (genSeamUFrame (prefixCoords pb))
      (polyToE32 (T_drop (prefixCoords pb)+genSeamW (prefixCoords pb) (seam24W b)))) :=
    (divisor24U_rank_exact b).mp hb.2.2
  have hUa:=divisorLiteral_U_read pa (a 8) (a 9) (a 10) (a 11)
    (seam24V a) (seam24U a) (seam24W a) hFa
  have hUb:=divisorLiteral_U_read pb (b 8) (b 9) (b 10) (b 11)
    (seam24V b) (seam24U b) (seam24W b) hFb
  change seamMovingRead (divisorActualUInput pa
    (polyToE32 (genFiniteM (prefixCoords pa) (a 8) (a 9) (a 10) (a 11) (seam24V a)))
    (divisorActualTplusW pa (seam24W a)) (bCanonicalBasis (divisor24Proj a) 7))=seam24U a at hUa
  change seamMovingRead (divisorActualUInput pb
    (polyToE32 (genFiniteM (prefixCoords pb) (b 8) (b 9) (b 10) (b 11) (seam24V b)))
    (divisorActualTplusW pb (seam24W b)) (bCanonicalBasis (divisor24Proj b) 7))=seam24U b at hUb
  rw [hp,hρ,haa,hs,hx,hL,hw,he] at hUa
  have hu:seam24U a=seam24U b:=hUa.symm.trans hUb
  funext i;fin_cases i
  · exact congrFun hp (0:Fin 8)
  · exact congrFun hp (1:Fin 8)
  · exact congrFun hp (2:Fin 8)
  · exact congrFun hp (3:Fin 8)
  · exact congrFun hp (4:Fin 8)
  · exact congrFun hp (5:Fin 8)
  · exact congrFun hp (6:Fin 8)
  · exact congrFun hp (7:Fin 8)
  · exact hρ
  · exact haa
  · exact hs
  · exact hx
  · exact congrFun hL (0:Fin 3)
  · exact congrFun hL (1:Fin 3)
  · exact congrFun hL (2:Fin 3)
  · exact congrFun hu (0:Fin 5)
  · exact congrFun hu (1:Fin 5)
  · exact congrFun hu (2:Fin 5)
  · exact congrFun hu (3:Fin 5)
  · exact congrFun hu (4:Fin 5)
  · exact congrFun hw (0:Fin 4)
  · exact congrFun hw (1:Fin 4)
  · exact congrFun hw (2:Fin 4)
  · exact congrFun hw (3:Fin 4)

#print axioms divisor24Guard_inj

end
end MultiplicationBudget.DropUnion

end
end PhysicalPart3

-- Source BDivisorActualRelativeObsGuard
section PhysicalPart4
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Polynomial Matrix Filter Topology Metric
noncomputable section
set_option maxHeartbeats 900000

theorem divisor24ObsGuard_eventually :
    ∀ᶠ a in 𝓝 divisor24Center, divisorObsGuard (divisor24ReadData (divisor24Proj a)) := by
  let a0:=divisor24Center
  have hPiv:(pivotBlock8 (shapePiv8 .product20) (divisor24Proj a0)).det≠0:=
    divisorFiniteProj_pivotDet _ _ _ _ _ _ _ _
  have hp:ContinuousAt (fun a=>bProjectorPrefixCoords (divisor24Proj a)) a0:=
    (bProjectorPrefixCoords_continuousAt hPiv).comp continuous_divisor24Proj.continuousAt
  have hF:ContinuousAt (fun a=>bCanonicalBasis (divisor24Proj a) 6) a0:=
    ((continuous_apply (6:Fin 8)).continuousAt.comp (bCanonicalBasis_continuousAt hPiv)).comp
      continuous_divisor24Proj.continuousAt
  have hdata:ContinuousAt (fun a=>divisor24ReadData (divisor24Proj a)) a0:=hp.prodMk hF
  have hcenter:divisorObsGuard (divisor24ReadData (divisor24Proj a0)):=by
    have he:divisor24Proj a0=divisorRealCenter:=divisor24Center_exact
    rw [he]
    obtain ⟨q,hq,hqeq⟩:=divisorLiteral_fifth_actual divisorCenterPrefix 0 0 1 0 divisorCenterL 0 divisorCenterW
    have hp0:(divisor24ReadData divisorRealCenter).1=divisorCenterPrefix:=
      divisorLiteral_prefix_actual divisorCenterPrefix 0 0 1 0 divisorCenterL 0 divisorCenterW
    have hLX:eplusPoly (divisorCenterL 0) (divisorCenterL 1) (divisorCenterL 2)=X:=by simp [divisorCenterL,eplusPoly]
    rw [hLX] at hqeq
    exact divisorObsGuard_center _ hp0 q (by rwa [hp0]) (by rwa [hp0])
  exact hdata.eventually_mem (divisorObsGuard_open.mem_nhds hcenter)

#print axioms divisor24ObsGuard_eventually

end
end MultiplicationBudget.DropUnion

end
end PhysicalPart4

-- Source BDivisorActualRelativeKGuard
section PhysicalPart5
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Polynomial Matrix Filter Topology Metric
noncomputable section
set_option maxHeartbeats 900000

theorem divisor24KGuard_eventually :
    ∀ᶠ a in 𝓝 divisor24Center, K_drop (seam24Prefix a)
      (eplusPoly (seam24V a 0) (seam24V a 1) (seam24V a 2))≠0 := by
  let f : (Fin 8→ℝ)×(Fin 3→ℝ)→(Fin 3→ℝ) := fun z=>
    K_drop (prefixCoords z.1) (eplusPoly (z.2 0) (z.2 1) (z.2 2))
  let g : Seam24→(Fin 8→ℝ)×(Fin 3→ℝ) := fun a=>(divisor24PrefixVec a,seam24V a)
  have hf:Continuous f:=continuous_divisorLiteralK
  have hg:Continuous g:=(continuous_pi fun i=>continuous_apply (Fin.castLE (by decide:8≤24) i)).prodMk
    (show Continuous seam24V from continuous_pi fun i=>continuous_apply _)
  have hp0:divisor24PrefixVec divisor24Center=divisorCenterPrefix:=by
    funext i; fin_cases i <;> rfl
  have hl0:seam24V divisor24Center=divisorCenterL:=by
    unfold divisor24Center
    exact seamPack_v _ _ _ _ _ _ _ _
  have hg0:g divisor24Center=(divisorCenterPrefix,divisorCenterL):=Prod.ext hp0 hl0
  have hk0:(f ∘ g) divisor24Center≠0:=by
    change f (g divisor24Center)≠0
    rw [hg0]
    exact divisorLiteralCenter_K_ne
  have hc:Continuous (f ∘ g):=hf.comp hg
  filter_upwards [hc.continuousAt.eventually_ne hk0] with a ha
  change K_drop (prefixCoords (divisor24PrefixVec a))
    (eplusPoly (seam24V a 0) (seam24V a 1) (seam24V a 2))≠0 at ha
  rwa [divisor24PrefixVec_exact] at ha

#print axioms divisor24KGuard_eventually

end
end MultiplicationBudget.DropUnion

end
end PhysicalPart5

-- Source BDivisorActualRelativeRankContinuity
section PhysicalPart6
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Polynomial Matrix Filter Topology Metric
noncomputable section
set_option maxHeartbeats 900000

private theorem typed_at_comp {X Y Z:Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f:Y→Z) (g:X→Y) (x:X) (hf:ContinuousAt f (g x)) (hg:ContinuousAt g x) :
    ContinuousAt (f ∘ g) x := hf.comp hg

theorem divisor24UInput_continuousAt_center : ContinuousAt divisor24UInput divisor24Center := by
  let a0:=divisor24Center
  have hpvec:Continuous divisor24PrefixVec:=continuous_pi fun i=>continuous_apply _
  have hW:Continuous seam24W:=continuous_pi fun i=>continuous_apply _
  have hM:ContinuousAt divisor24MVec a0:=
    (continuous_apply (6:Fin 8)).continuousAt.comp (divisor24Basis_smooth a0 0).continuousAt
  let fT : (Fin 8→ℝ)×(Fin 4→ℝ)→E32 := fun z=>divisorActualTplusW z.1 z.2
  let gT : Seam24→(Fin 8→ℝ)×(Fin 4→ℝ) := fun a=>(divisor24PrefixVec a,seam24W a)
  have hfT:Continuous fT:=continuous_divisorActualTplusW
  have hgT:Continuous gT:=hpvec.prodMk hW
  have hT:ContinuousAt divisor24TplusW a0:=typed_at_comp fT gT a0 hfT.continuousAt hgT.continuousAt
  let f : (Fin 8→ℝ)×E32×E32×E32→SeamMovingReadInput 5 7 :=
    fun z=>divisorActualUInput z.1 z.2.1 z.2.2.1 z.2.2.2
  let g : Seam24→(Fin 8→ℝ)×E32×E32×E32 :=
    fun a=>(divisor24PrefixVec a,divisor24MVec a,divisor24TplusW a,0)
  have hf:Continuous f:=continuous_divisorActualUInput
  have hg:ContinuousAt g a0:=hpvec.continuousAt.prodMk (hM.prodMk (hT.prodMk continuousAt_const))
  exact typed_at_comp f g a0 hf.continuousAt hg

#print axioms divisor24UInput_continuousAt_center

end
end MultiplicationBudget.DropUnion

end
end PhysicalPart6

-- Source BDivisorActualRelativeRankSample
section PhysicalPart7
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Polynomial Matrix Filter Topology Metric
noncomputable section
set_option maxHeartbeats 900000

theorem divisor24UInput_old_rank_center :
    LinearIndependent ℝ (divisor24UInput divisor24Center).1 := by
  change LinearIndependent ℝ (genSeamOldFrame (prefixCoords divisorCenterPrefix)
    (vecPoly32 (polyToE32 (genFiniteM (prefixCoords divisorCenterPrefix) 0 0 1 0 divisorCenterL))))
  have hM0cap:HasCap 32 (genFiniteM (prefixCoords divisorCenterPrefix) 0 0 1 0 divisorCenterL):=
    hasCap_mono (by decide) (genFiniteM_cap _ _ _ _ _ _).1
  rw [vecPoly32_polyToE32 hM0cap]
  exact genFiniteOldFrame_independent _ _ (genFiniteM_cap _ _ _ _ _ _).2

theorem divisor24UInput_moving_rank_center :
    LinearIndependent ℝ (movingEdgeColumns (divisor24UInput divisor24Center).1
      (divisor24UInput divisor24Center).2.1 (divisor24UInput divisor24Center).2.2.1) := by
  rw [divisor24U_rank_exact]
  change LinearIndependent ℝ (movingEdgeColumns
    (genSeamOldFrame (prefixCoords divisorCenterPrefix)
      (genFiniteM (prefixCoords divisorCenterPrefix) 0 0 1 0 divisorCenterL))
    (genSeamUFrame (prefixCoords divisorCenterPrefix))
    (polyToE32 (T_drop (prefixCoords divisorCenterPrefix)+genSeamW (prefixCoords divisorCenterPrefix) divisorCenterW)))
  exact divisorCenter_UColumns_independent

#print axioms divisor24UInput_old_rank_center
#print axioms divisor24UInput_moving_rank_center

end
end MultiplicationBudget.DropUnion

end
end PhysicalPart7

-- Source BDivisorActualRelativeRankGuard
section PhysicalPart8
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Polynomial Matrix Filter Topology Metric
noncomputable section
set_option maxHeartbeats 900000

private theorem typed_rank_eventually {X:Type*} [TopologicalSpace X]
    (I:X→SeamMovingReadInput 5 7) (x:X) (hI:ContinuousAt I x)
    (hG:LinearIndependent ℝ (I x).1)
    (hF:LinearIndependent ℝ (movingEdgeColumns (I x).1 (I x).2.1 (I x).2.2.1)) :
    ∀ᶠ a in 𝓝 x, LinearIndependent ℝ (movingEdgeColumns (I a).1
      (I a).2.1 (I a).2.2.1) :=
  (hI.tendsto.eventually (seamMovingRead_eventual_rank (I x) hG hF)).mono fun _ h=>h.2

theorem divisor24RankGuard_eventually :
    ∀ᶠ a in 𝓝 divisor24Center, LinearIndependent ℝ (movingEdgeColumns (divisor24UInput a).1
      (divisor24UInput a).2.1 (divisor24UInput a).2.2.1) :=
  typed_rank_eventually divisor24UInput divisor24Center divisor24UInput_continuousAt_center
    divisor24UInput_old_rank_center divisor24UInput_moving_rank_center

#print axioms divisor24RankGuard_eventually

end
end MultiplicationBudget.DropUnion

end
end PhysicalPart8

-- Source BDivisorActualRelativeInjectivity
section PhysicalPart9
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Polynomial Matrix Filter Topology Metric
noncomputable section
set_option maxHeartbeats 900000

theorem divisor24Guard_eventually : ∀ᶠ a in 𝓝 divisor24Center,divisor24Guard a := by
  filter_upwards [divisor24ObsGuard_eventually,divisor24KGuard_eventually,divisor24RankGuard_eventually] with a ha hk hr
  exact ⟨ha,hk,hr⟩

/-- True local centered B divisor homeomorphism onto the actual relative
locus: both exact sample-neighborhood image and injectivity of its
literal compact parameter ball. -/
theorem divisor24RelativeLocalHomeomorphism :
    ∃ r>0,∃ δ>0, (divisorCenteredOrdinary ∩ ball divisorRealCenter δ =
      (divisor24Proj '' closedBall divisor24Center r) ∩ ball divisorRealCenter δ) ∧
      Nonempty ((closedBall divisor24Center r) ≃ₜ (divisor24Proj '' closedBall divisor24Center r)) := by
  obtain ⟨R,hR,hball⟩:=Metric.mem_nhds_iff.mp divisor24Guard_eventually
  have hr:0<R/2:=by linarith
  obtain ⟨δ,hδ,he⟩:=divisor24RelativeLocalImage (R/2) hr
  have hSub:closedBall divisor24Center (R/2)⊆{a|divisor24Guard a}:=by
    intro a ha
    exact hball (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp ha)
      (by linarith only [hR] : R/2<R)))
  have hHomeo:=local_half_image_homeomorphic (isCompact_closedBall divisor24Center (R/2))
    continuous_divisor24Proj.continuousOn (divisor24Guard_inj.mono hSub)
  exact ⟨R/2,hr,δ,hδ,he,hHomeo⟩

#print axioms divisor24RelativeLocalHomeomorphism
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart9
