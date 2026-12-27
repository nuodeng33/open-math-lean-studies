module
public import Ch4Geom.M021
public import Ch4Geom.M025
public import Ch4Geom.M022
public import Ch4Geom.M023

-- Source DropUnion.AActualTerminalRepresentation
section PhysicalPart1
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section
set_option maxHeartbeats 1000000

lemma actual_prefixSpan_common6 (s:Rank32.Shape) (u:Fin 25→ℝ) :
    normPrefixSpan s u 6=normPrefixSpan .product20 u 6 := by
  change normPrefixPoly6 s u=normPrefixPoly6 .product20 u
  exact bNorm_common_poly6 s u

lemma aShiftOld_span_le (u:Fin 25→ℝ) :
    Submodule.map (bShiftLin (bCenter u)) (normPrefixSpan .square16 u 7) ≤
      aOld (bCenteredPrefix u) (aShiftA u) (aShiftB u) (aShiftOmega u) (aShiftP u) := by
  rw [normPrefixSpan,Submodule.map_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨_,⟨i,hi,rfl⟩,rfl⟩
  by_cases hi6:i.val<6
  · apply Submodule.mem_sup_left
    rw [←bCenter_prefix_span,←actual_prefixSpan_common6 .square16 u]
    exact Submodule.mem_map_of_mem (Submodule.subset_span ⟨i,hi6,rfl⟩)
  have h6:i=6 := Fin.ext (by omega)
  subst i
  let p:=bCenteredPrefix u
  let M:=M_A_poly p (aShiftA u) (aShiftB u) (aShiftOmega u) (aShiftP u)
  have hdiff:=aShiftFifth_mod_V u
  have hM:M∈aOld p (aShiftA u) (aShiftB u) (aShiftOmega u) (aShiftP u) :=
    Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton M))
  have hh := Submodule.add_mem _ (Submodule.mem_sup_left hdiff) hM
  rw [sub_add_cancel] at hh
  exact hh

lemma vecPoly32_mem_prefix_any {s:Rank32.Shape} {u:Fin 25→ℝ} {r:ℕ} {x:E32}
    (hx:x∈firstBasisSpan8 (normBasis25 s u) r) : vecPoly32 x∈normPrefixSpan s u r := by
  unfold firstBasisSpan8 at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,hi,rfl⟩ := hx
    change vecPoly32 (polyToE32 (normPolyBasis25 s u i))∈normPrefixSpan s u r
    rw [vecPoly32_polyToE32 (hasCap_mono ((wirePolyBasis35_triangular s 0).2.1 i)
      (normPolyBasis25_triangular s u i).1)]
    exact Submodule.subset_span ⟨i,hi,rfl⟩
  | zero =>
    have h:vecPoly32 (0:E32)=0 := by unfold vecPoly32;simp
    rw [h]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [vecPoly32_add];exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [vecPoly32_smul];exact Submodule.smul_mem _ _ hx

/-- Last monic canonical vector differs from the actual degree-32 register by exactly
the first seven physical vectors (not just some polynomial cap31). -/
lemma actual_last_canonical_div (s:Rank32.Shape) (u:Fin 25→ℝ) :
    normPolyBasis25 s u 7-vecPoly32 (acCanonicalBasis s (normProj25 s u) 7)∈normPrefixSpan s u 7 := by
  let P:=normProj25 s u
  let G:=normBasis25 s u
  let B:=acCanonicalBasis s P
  have hd:=actual_norm_pivot_det s u
  have hr:=pivotReadBasis8_reconstruct (shapePiv8 s) (normProj25_frame_fixes s u).1 hd
    ((normProj25_frame_fixes s u).2 7)
  change G 7=∑ j:Fin 8,G 7 (shapePiv8 s j) • B j at hr
  have hdiag:G 7 (shapePiv8 s 7)=1 := (normPolyBasis25_triangular s u 7).2
  rw [←Finset.sum_erase_add _ _ (Finset.mem_univ (7:Fin 8)),hdiag,one_smul] at hr
  have hm:G 7-B 7∈firstBasisSpan8 G 7 := by
    rw [actual_fifth_prefix_recovery s s u hd,hr,add_sub_cancel_right]
    apply Submodule.sum_mem
    intro i hi
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,by have hne:i≠7 := (Finset.mem_erase.mp hi).1; omega,rfl⟩)
  have h:=vecPoly32_mem_prefix_any hm
  rw [vecPoly32_sub] at h
  change vecPoly32 (polyToE32 (normPolyBasis25 s u 7))-vecPoly32 (B 7)∈_ at h
  rwa [vecPoly32_polyToE32 (hasCap_mono ((wirePolyBasis35_triangular s 0).2.1 7) (normPolyBasis25_triangular s u 7).1)] at h

lemma aV_split_constant (p:PrefixParams) {L:ℝ[X]} (hL:L∈V_sub p) :
    L-C (L.coeff 0)∈VPlus_sub p := by
  have h1:(1:ℝ[X])∈V_sub p := Submodule.subset_span ⟨0,rfl⟩
  exact centered_V_const0_memPlus _ (Submodule.sub_mem _ hL (prefix_const_mem _ h1 _))
    (by simp [coeff_C])

/-- The complete real actual A raw terminal register, after affine centering, has
the original terminal mean/square representation modulo the true old seven-space.
All operand constants and the alternate fifth representative are absorbed into
old-space shifts, with no sign assumption on N. -/
theorem aActualTerminal_repr (u:Fin 25→ℝ) :
    let p:=bCenteredPrefix u
    let M:=M_A_poly p (aShiftA u) (aShiftB u) (aShiftOmega u) (aShiftP u)
    ∃ mean∈VPlus_sub p,∃ N∈VPlus_sub p,
      (vecPoly32 (acCanonicalBasis .square16 (normProj25 .square16 u) 7)).comp (X+C (bCenter u))-
        aTerminal M mean N∈aOld p (aShiftA u) (aShiftB u) (aShiftOmega u) (aShiftP u) := by
  dsimp only
  let p:=bCenteredPrefix u
  let M:=M_A_poly p (aShiftA u) (aShiftB u) (aShiftOmega u) (aShiftP u)
  let rawM:=normPolyBasis25 .square16 u 6
  let U:=aOld p (aShiftA u) (aShiftB u) (aShiftOmega u) (aShiftP u)
  let v1:Fin 5→ℝ := ![u 15,u 16,u 17,u 18,u 19]
  let v2:Fin 5→ℝ := ![u 20,u 21,u 22,u 23,u 24]
  let L:=rawM.comp (X+C (bCenter u))+ (aLowShift u v1).comp (X+C (bCenter u))-M
  let R:=rawM.comp (X+C (bCenter u))+ (aLowShift u v2).comp (X+C (bCenter u))-M
  have hshift (v:Fin 5→ℝ) : (aLowShift u v).comp (X+C (bCenter u))∈V_sub p := by
    rw [←bCenter_prefix_span,←actual_prefixSpan_common6 .square16 u]
    exact Submodule.mem_map_of_mem (aLowShift_mem u v)
  have hL:L∈V_sub p := by
    unfold L
    rw [show rawM.comp (X+C (bCenter u))+(aLowShift u v1).comp (X+C (bCenter u))-M=
      (rawM.comp (X+C (bCenter u))-M)+(aLowShift u v1).comp (X+C (bCenter u)) by ring]
    exact Submodule.add_mem _ (aShiftFifth_mod_V u) (hshift v1)
  have hR:R∈V_sub p := by
    unfold R
    rw [show rawM.comp (X+C (bCenter u))+(aLowShift u v2).comp (X+C (bCenter u))-M=
      (rawM.comp (X+C (bCenter u))-M)+(aLowShift u v2).comp (X+C (bCenter u)) by ring]
    exact Submodule.add_mem _ (aShiftFifth_mod_V u) (hshift v2)
  let L0:=L-C (L.coeff 0)
  let R0:=R-C (R.coeff 0)
  have hL0:L0∈VPlus_sub p:=aV_split_constant _ hL
  have hR0:R0∈VPlus_sub p:=aV_split_constant _ hR
  let mean:=C (1/2:ℝ)*(L0+R0)
  let N:=C (1/2:ℝ)*(L0-R0)
  have hm:mean∈VPlus_sub p := by unfold mean;rw [←poly_smul]; exact Submodule.smul_mem _ _ (Submodule.add_mem _ hL0 hR0)
  have hn:N∈VPlus_sub p := by unfold N;rw [←poly_smul]; exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hL0 hR0)
  have h1:(1:ℝ[X])∈V_sub p := Submodule.subset_span ⟨0,rfl⟩
  have hM:M∈U:=Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton M))
  have hL':M+L0∈U := Submodule.add_mem _ hM (Submodule.mem_sup_left (aVPlus_le_V p hL0))
  have hR':M+R0∈U := Submodule.add_mem _ hM (Submodule.mem_sup_left (aVPlus_le_V p hR0))
  have hform:normPolyBasis25 .square16 u 7=(rawM+aLowShift u v1)*(rawM+aLowShift u v2) := by
    change (rawM+C (u 15)*normX .square16 u+C (u 16)*normS .square16 u+C (u 17)*normQ .square16 u+
      C (u 18)*normH .square16 u+C (u 19)*normT .square16 u)*
      (rawM+C (u 20)*normX .square16 u+C (u 21)*normS .square16 u+C (u 22)*normQ .square16 u+
      C (u 23)*normH .square16 u+C (u 24)*normT .square16 u)=_
    unfold aLowShift v1 v2
    simp; ring
  have hraw:(normPolyBasis25 .square16 u 7).comp (X+C (bCenter u))=(M+L)*(M+R) := by
    rw [hform,mul_comp,add_comp,add_comp]
    unfold L R
    ring
  have heq : (M+L0)*(M+R0)=aTerminal M mean N := by
    unfold aTerminal mean N
    have hC:2*C (1/2:ℝ)=(1:ℝ[X]) := by rw [←map_ofNat C 2,←map_mul];norm_num
    calc
      _=M^2+(2*C (1/2:ℝ))*(M*(L0+R0))+(2*C (1/2:ℝ))^2*(L0*R0) := by rw [hC,one_pow,one_mul,one_mul];ring
      _=_ := by ring
  have hd : (M+L)*(M+R)-(M+L0)*(M+R0)=
      C (R.coeff 0)*(M+L0)+C (L.coeff 0)*(M+R0)+C (L.coeff 0*R.coeff 0) := by
    unfold L0 R0
    rw [map_mul]
    ring
  have hRaw:(normPolyBasis25 .square16 u 7).comp (X+C (bCenter u))-aTerminal M mean N∈U := by
    rw [hraw,←heq,hd,←poly_smul,←poly_smul]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ hL')
      (Submodule.smul_mem _ _ hR')) (Submodule.mem_sup_left (prefix_const_mem _ h1 _))
  have hCanon := aShiftOld_span_le u (Submodule.mem_map_of_mem (actual_last_canonical_div .square16 u))
  change ((normPolyBasis25 .square16 u 7-vecPoly32 (acCanonicalBasis .square16 (normProj25 .square16 u) 7)).comp
    (X+C (bCenter u)))∈U at hCanon
  rw [sub_comp] at hCanon
  refine ⟨mean,hm,N,hn,?_⟩
  have hFinal:=Submodule.sub_mem _ hRaw hCanon
  convert hFinal using 1
  ring

#print axioms aActualTerminal_repr
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart1

-- Source BGeneralSeamInverseFifth
section PhysicalPart2
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Polynomial Matrix Filter Topology
noncomputable section
set_option maxHeartbeats 500000

def seamPack (p : Fin 8→ℝ) (r s x τ : ℝ) (v : Fin 3→ℝ) (u : Fin 5→ℝ) (w : Fin 4→ℝ) : Seam24 :=
  Fin.append p (Fin.append ![r,s,x,τ] (Fin.append v (Fin.append u w)))

theorem seamPack_continuous {α : Type*} [TopologicalSpace α] {z : α}
    {p : α→Fin 8→ℝ} {r s x τ : α→ℝ} {v : α→Fin 3→ℝ} {u : α→Fin 5→ℝ} {w : α→Fin 4→ℝ}
    (hp : ContinuousAt p z) (hr : ContinuousAt r z) (hs : ContinuousAt s z)
    (hx : ContinuousAt x z) (hτ : ContinuousAt τ z) (hv : ContinuousAt v z)
    (hu : ContinuousAt u z) (hw : ContinuousAt w z) :
    ContinuousAt (fun t=>seamPack (p t) (r t) (s t) (x t) (τ t) (v t) (u t) (w t)) z := by
  apply continuousAt_pi.mpr; intro i
  fin_cases i
  · change ContinuousAt (fun t=>p t 0) z; exact (continuous_apply 0).continuousAt.comp hp
  · change ContinuousAt (fun t=>p t 1) z; exact (continuous_apply 1).continuousAt.comp hp
  · change ContinuousAt (fun t=>p t 2) z; exact (continuous_apply 2).continuousAt.comp hp
  · change ContinuousAt (fun t=>p t 3) z; exact (continuous_apply 3).continuousAt.comp hp
  · change ContinuousAt (fun t=>p t 4) z; exact (continuous_apply 4).continuousAt.comp hp
  · change ContinuousAt (fun t=>p t 5) z; exact (continuous_apply 5).continuousAt.comp hp
  · change ContinuousAt (fun t=>p t 6) z; exact (continuous_apply 6).continuousAt.comp hp
  · change ContinuousAt (fun t=>p t 7) z; exact (continuous_apply 7).continuousAt.comp hp
  · change ContinuousAt r z; exact hr
  · change ContinuousAt s z; exact hs
  · change ContinuousAt x z; exact hx
  · change ContinuousAt τ z; exact hτ
  · change ContinuousAt (fun t=>v t 0) z; exact (continuous_apply 0).continuousAt.comp hv
  · change ContinuousAt (fun t=>v t 1) z; exact (continuous_apply 1).continuousAt.comp hv
  · change ContinuousAt (fun t=>v t 2) z; exact (continuous_apply 2).continuousAt.comp hv
  · change ContinuousAt (fun t=>u t 0) z; exact (continuous_apply 0).continuousAt.comp hu
  · change ContinuousAt (fun t=>u t 1) z; exact (continuous_apply 1).continuousAt.comp hu
  · change ContinuousAt (fun t=>u t 2) z; exact (continuous_apply 2).continuousAt.comp hu
  · change ContinuousAt (fun t=>u t 3) z; exact (continuous_apply 3).continuousAt.comp hu
  · change ContinuousAt (fun t=>u t 4) z; exact (continuous_apply 4).continuousAt.comp hu
  · change ContinuousAt (fun t=>w t 0) z; exact (continuous_apply 0).continuousAt.comp hw
  · change ContinuousAt (fun t=>w t 1) z; exact (continuous_apply 1).continuousAt.comp hw
  · change ContinuousAt (fun t=>w t 2) z; exact (continuous_apply 2).continuousAt.comp hw
  · change ContinuousAt (fun t=>w t 3) z; exact (continuous_apply 3).continuousAt.comp hw

def seamFifthData (P : Mat33) : SeamFifthInput := (bProjectorPrefixCoords P,bCanonicalBasis P 6)

def seamFifthPack (P : Mat33) : Seam24 :=
  let z:=seamFifthData P
  seamPack z.1 (seamFifthRho z) (seamFifthS z) (seamFifthX z) (seamFifthTau z) (seamFifthV z) 0 0

theorem seamFifthData_exact (p : PrefixParams) (hD : p.D0_drop≠0)
    (ρ s x τ : ℝ) (v : Fin 3→ℝ) (hv : v≠0) (u : Fin 5→ℝ) (w : Fin 4→ℝ) :
    seamFifthPack (genSeamProj p ρ s x τ v u w)=
      seamPack ![p.h,p.B,p.chi,p.d0,p.f,p.t6,p.t5,p.t3] ρ s x τ v 0 0 := by
  let P:=genSeamProj p ρ s x τ v u w
  let z:=seamFifthData P
  have hp := (genSeam_prefix_readout p hD ρ s x τ v u w).2
  have hpp : prefixCoords z.1=p := by
    change prefixCoords (bProjectorPrefixCoords P)=p
    rw [hp]
    cases p; rfl
  obtain ⟨q,hq,hqeq⟩:=genSeam_original_fifth p ρ s x τ v u w
  have hcap : HasCap 32 (genSeamM p ρ s x τ v+q) :=
    hasCap_add (hasCap_mono (by decide) (genSeamM_cap p ρ s x τ v).1)
      (hasCap_mono (by decide) (mem_V_sub_props p hq).1)
  have hP : vecPoly32 z.2=genSeamM p ρ s x τ v+q := by
    change vecPoly32 (pivotReadBasis8 (shapePiv8 .product20) P 6)=_
    rw [hqeq,vecPoly32_polyToE32 hcap]
  obtain ⟨hρ,_,hs,hx,hv'⟩:=genSeamFullFifthReadout p hD ρ s x τ v q hq
  have hT:=genSeamTau_readout p hD ρ s x τ v hv q hq
  unfold seamFifthPack
  change seamPack z.1 (seamFifthRho z) (seamFifthS z) (seamFifthX z) (seamFifthTau z) (seamFifthV z) 0 0=_
  rw [show z.1=![p.h,p.B,p.chi,p.d0,p.f,p.t6,p.t5,p.t3] from hp]
  have hR : seamFifthRho z=ρ := by unfold seamFifthRho; rw [hpp,hP,hρ]
  have hS : seamFifthS z=s := by unfold seamFifthS; rw [hpp,hP,hs]
  have hX : seamFifthX z=x := by unfold seamFifthX; rw [hpp,hP,hx]
  have hTau : seamFifthTau z=τ := by unfold seamFifthTau; rw [hpp,hP,hT]
  have hV : seamFifthV z=v := by unfold seamFifthV; rw [hpp,hP,hv']
  rw [hR,hS,hX,hTau,hV]

theorem seamFifthPack_continuousAt (P : Mat33)
    (hd : (pivotBlock8 (shapePiv8 .product20) P).det≠0)
    (hD : (prefixCoords (bProjectorPrefixCoords P)).D0_drop≠0)
    (hv : seamFifthV (seamFifthData P)≠0) :
    ContinuousAt seamFifthPack P := by
  have hdata : ContinuousAt seamFifthData P :=
    (bProjectorPrefixCoords_continuousAt hd).prodMk ((continuous_apply (6:Fin 8)).continuousAt.comp (bCanonicalBasis_continuousAt hd))
  obtain ⟨hρ,_,hs,hx,hV⟩ := seamFifth_read_continuousAt (seamFifthData P) hD
  have hτ := seamFifth_tau_continuousAt (seamFifthData P) hD hv
  exact seamPack_continuous (bProjectorPrefixCoords_continuousAt hd) (hρ.comp hdata) (hs.comp hdata)
    (hx.comp hdata) (hτ.comp hdata) (hV.comp hdata) continuousAt_const continuousAt_const

#print axioms seamFifthData_exact
#print axioms seamFifthPack_continuousAt
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart2

-- Source BGeneralSeamInverseLast
section PhysicalPart3
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Polynomial Matrix Filter Topology
noncomputable section
set_option maxHeartbeats 500000

/-- Actual final two inverse inputs use the reconstructed representative M,
not its arbitrary canonical representative modulo V. -/
def seamInverseMVec (P : Mat33) : E32 := seam24Basis (seamFifthPack P) 6
def seamInverseWData (P : Mat33) : SeamMovingReadInput 4 17 :=
  let z := bProjectorPrefixCoords P
  let p := prefixCoords z
  let M := seamInverseMVec P
  (aV2Frame p,genSeamWFrame p,M,bCanonicalBasis P 7-vecProd32 M (centeredTVec z))
def seamInverseW (P : Mat33) : Fin 4→ℝ := seamMovingRead (seamInverseWData P)
def seamInverseTplusW (P : Mat33) : E32 :=
  let z := bProjectorPrefixCoords P
  centeredTVec z+edgeCompVec (genSeamWFrame (prefixCoords z)) (seamInverseW P)
def seamInverseUData (P : Mat33) : SeamMovingReadInput 5 7 :=
  let p:=prefixCoords (bProjectorPrefixCoords P)
  let M:=seamInverseMVec P
  let T:=seamInverseTplusW P
  (genSeamOldFrame p (vecPoly32 M),genSeamUFrame p,T,bCanonicalBasis P 7-vecProd32 M T)
def seamInverseU (P : Mat33) : Fin 5→ℝ := seamMovingRead (seamInverseUData P)

def seam24Inverse (P : Mat33) : Seam24 :=
  let z:=seamFifthData P
  seamPack z.1 (seamFifthRho z) (seamFifthS z) (seamFifthX z) (seamFifthTau z) (seamFifthV z) (seamInverseU P) (seamInverseW P)

theorem seamPack_prefix (p : Fin 8→ℝ) (ρ s x τ : ℝ) (v : Fin 3→ℝ) (u : Fin 5→ℝ) (w : Fin 4→ℝ) :
    seam24Prefix (seamPack p ρ s x τ v u w)=prefixCoords p := rfl
theorem seamPack_v (p : Fin 8→ℝ) (ρ s x τ : ℝ) (v : Fin 3→ℝ) (u : Fin 5→ℝ) (w : Fin 4→ℝ) :
    seam24V (seamPack p ρ s x τ v u w)=v := by ext i; fin_cases i <;> rfl
theorem seamPack_u (p : Fin 8→ℝ) (ρ s x τ : ℝ) (v : Fin 3→ℝ) (u : Fin 5→ℝ) (w : Fin 4→ℝ) :
    seam24U (seamPack p ρ s x τ v u w)=u := by ext i; fin_cases i <;> rfl
theorem seamPack_w (p : Fin 8→ℝ) (ρ s x τ : ℝ) (v : Fin 3→ℝ) (u : Fin 5→ℝ) (w : Fin 4→ℝ) :
    seam24W (seamPack p ρ s x τ v u w)=w := by ext i; fin_cases i <;> rfl

theorem seamInverseM_exact (p : PrefixParams) (hD : p.D0_drop≠0)
    (ρ s x τ : ℝ) (v : Fin 3→ℝ) (hv : v≠0) (u : Fin 5→ℝ) (w : Fin 4→ℝ) :
    seamInverseMVec (genSeamProj p ρ s x τ v u w)=polyToE32 (genSeamM p ρ s x τ v) := by
  unfold seamInverseMVec
  rw [seamFifthData_exact p hD ρ s x τ v hv u w]
  have hp : prefixCoords ![p.h,p.B,p.chi,p.d0,p.f,p.t6,p.t5,p.t3]=p := by cases p; rfl
  unfold seam24Basis
  rw [seamPack_prefix,hp,seamPack_v]
  rfl

theorem seamInverseW_exact_rank (p : PrefixParams) (hD : p.D0_drop≠0)
    (ρ s x τ : ℝ) (v : Fin 3→ℝ) (hv : v≠0) (u : Fin 5→ℝ) (w : Fin 4→ℝ)
    (hF : LinearIndependent ℝ (movingEdgeColumns (aV2Frame p) (genSeamWFrame p) (polyToE32 (genSeamM p ρ s x τ v)))) :
    seamInverseW (genSeamProj p ρ s x τ v u w)=w := by
  let P:=genSeamProj p ρ s x τ v u w
  let M:=genSeamM p ρ s x τ v
  obtain ⟨c,q,hq,hY⟩:=genSeam_original_sixth p ρ s x τ v u w
  have hp := (genSeam_prefix_readout p hD ρ s x τ v u w).2
  have hp' : prefixCoords (bProjectorPrefixCoords P)=p := by rw [hp]; cases p; rfl
  have hM:=seamInverseM_exact p hD ρ s x τ v hv u w
  have hR:=genSeamWRead_exact_rank p hD ρ s x τ v hF u w c q hq
  change genSeamWRead p M (genSeamZ p ρ s x τ v u w+C c*M+q)=w at hR
  unfold seamInverseW seamInverseWData seamMovingRead
  change edgeLeftInverse (movingEdgeColumns (aV2Frame (prefixCoords (bProjectorPrefixCoords P)))
      (genSeamWFrame (prefixCoords (bProjectorPrefixCoords P))) (seamInverseMVec P))*ᵥ
      gramAnn (aV2Frame (prefixCoords (bProjectorPrefixCoords P)))
      (bCanonicalBasis P 7-vecProd32 (seamInverseMVec P) (centeredTVec (bProjectorPrefixCoords P)))=w
  rw [hp',hM,show centeredTVec (bProjectorPrefixCoords P)=polyToE32 (T_drop p) from congrArg (fun a=>polyToE32 (T_drop a)) hp']
  change edgeLeftInverse (movingEdgeColumns (aV2Frame p) (genSeamWFrame p) (polyToE32 M))*ᵥ
    gramAnn (aV2Frame p) (pivotReadBasis8 (shapePiv8 .product20) P 7-vecProd32 (polyToE32 M) (polyToE32 (T_drop p)))=w
  rw [hY,vecProd32_poly _ _ (hasCap_mono (by decide) (genSeamM_cap p ρ s x τ v).1)
    (hasCap_mono (by decide) (hasCap_T p)),←map_sub]
  exact hR

theorem seamInverseU_exact_rank (p : PrefixParams) (hD : p.D0_drop≠0)
    (ρ s x τ : ℝ) (v : Fin 3→ℝ) (hv : v≠0) (u : Fin 5→ℝ) (w : Fin 4→ℝ)
    (hF : LinearIndependent ℝ (movingEdgeColumns (aV2Frame p) (genSeamWFrame p) (polyToE32 (genSeamM p ρ s x τ v))))
    (hF' : LinearIndependent ℝ (movingEdgeColumns (genSeamOldFrame p (genSeamM p ρ s x τ v)) (genSeamUFrame p) (polyToE32 (T_drop p+genSeamW p w)))) :
    seamInverseU (genSeamProj p ρ s x τ v u w)=u := by
  let P:=genSeamProj p ρ s x τ v u w
  let M:=genSeamM p ρ s x τ v
  let T:=T_drop p+genSeamW p w
  obtain ⟨c,q,hq,hY⟩:=genSeam_original_sixth p ρ s x τ v u w
  have hp := (genSeam_prefix_readout p hD ρ s x τ v u w).2
  have hp' : prefixCoords (bProjectorPrefixCoords P)=p := by rw [hp]; cases p; rfl
  have hM:=seamInverseM_exact p hD ρ s x τ v hv u w
  have hW:=seamInverseW_exact_rank p hD ρ s x τ v hv u w hF
  have hT : seamInverseTplusW P=polyToE32 T := by
    unfold seamInverseTplusW
    change centeredTVec (bProjectorPrefixCoords P)+edgeCompVec (genSeamWFrame (prefixCoords (bProjectorPrefixCoords P))) (seamInverseW P)=_
    rw [hp',hW,genSeamWFrame_eq,show centeredTVec (bProjectorPrefixCoords P)=polyToE32 (T_drop p) from congrArg (fun a=>polyToE32 (T_drop a)) hp',←map_add]
  have hTcap : HasCap 12 T := hasCap_add (hasCap_T p) (hasCap_mono (by decide) (genSeamW_cap p w))
  have hMcap : HasCap 32 M:=hasCap_mono (by decide) (genSeamM_cap p ρ s x τ v).1
  have hR:=genSeamURead_exact_rank p ρ s x τ v u w hF' c q hq
  change genSeamURead p M (genSeamZ p ρ s x τ v u w+C c*M+q) w=u at hR
  unfold seamInverseU seamInverseUData seamMovingRead
  change edgeLeftInverse (movingEdgeColumns (genSeamOldFrame (prefixCoords (bProjectorPrefixCoords P)) (vecPoly32 (seamInverseMVec P)))
      (genSeamUFrame (prefixCoords (bProjectorPrefixCoords P))) (seamInverseTplusW P))*ᵥ
      gramAnn (genSeamOldFrame (prefixCoords (bProjectorPrefixCoords P)) (vecPoly32 (seamInverseMVec P)))
      (pivotReadBasis8 (shapePiv8 .product20) P 7-vecProd32 (seamInverseMVec P) (seamInverseTplusW P))=u
  rw [hp',hM,hT,vecPoly32_polyToE32 hMcap,hY,vecProd32_poly _ _ hMcap (hasCap_mono (by decide) hTcap),←map_sub]
  exact hR

#print axioms seamInverseW_exact_rank
#print axioms seamInverseU_exact_rank
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart3

-- Source BGeneralSeamInverseDataContinuous
section PhysicalPart4
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Polynomial Matrix Filter Topology
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 3000

theorem seamWFrame_continuous : Continuous (fun z : Fin 8→ℝ=>genSeamWFrame (prefixCoords z)) := by
  apply continuous_pi; intro i; fin_cases i
  · change Continuous (fun _ : Fin 8→ℝ=>polyToE32 (X:ℝ[X])); exact continuous_const
  · change Continuous (fun _ : Fin 8→ℝ=>polyToE32 (S_poly:ℝ[X])); exact continuous_const
  · change Continuous (fun _ : Fin 8→ℝ=>polyToE32 (Q_poly:ℝ[X])); exact continuous_const
  · exact continuous_centeredHVec

theorem seamUFrame_continuous : Continuous (fun z : Fin 8→ℝ=>genSeamUFrame (prefixCoords z)) := by
  apply continuous_pi; intro i; fin_cases i
  · change Continuous (fun _ : Fin 8→ℝ=>polyToE32 (X:ℝ[X])); exact continuous_const
  · change Continuous (fun _ : Fin 8→ℝ=>polyToE32 (S_poly:ℝ[X])); exact continuous_const
  · change Continuous (fun _ : Fin 8→ℝ=>polyToE32 (Q_poly:ℝ[X])); exact continuous_const
  · exact continuous_centeredHVec
  · exact continuous_centeredTVec

theorem seamOldVec_continuous : Continuous (fun z : (Fin 8→ℝ)×E32=>genSeamOldFrame (prefixCoords z.1) (vecPoly32 z.2)) := by
  apply continuous_pi; intro i; fin_cases i
  · change Continuous (fun _ : (Fin 8→ℝ)×E32=>polyToE32 (1:ℝ[X])); exact continuous_const
  · change Continuous (fun _ : (Fin 8→ℝ)×E32=>polyToE32 (X:ℝ[X])); exact continuous_const
  · change Continuous (fun _ : (Fin 8→ℝ)×E32=>polyToE32 (S_poly:ℝ[X])); exact continuous_const
  · change Continuous (fun _ : (Fin 8→ℝ)×E32=>polyToE32 (Q_poly:ℝ[X])); exact continuous_const
  · exact continuous_centeredHVec.comp continuous_fst
  · exact continuous_centeredTVec.comp continuous_fst
  · change Continuous (fun z : (Fin 8→ℝ)×E32=>polyToE32 (vecPoly32 z.2))
    simp only [polyToE32_vecPoly32]; exact continuous_snd

theorem seamEdgeComp_continuous {n:ℕ} :
    Continuous (fun z : (Fin n→E32)×(Fin n→ℝ)=>edgeCompVec z.1 z.2) := by
  unfold edgeCompVec
  exact continuous_finsetSum _ (fun i _=>((continuous_apply i).comp continuous_snd).smul ((continuous_apply i).comp continuous_fst))

theorem seamInverseM_continuousAt (P : Mat33)
    (hd : (pivotBlock8 (shapePiv8 .product20) P).det≠0)
    (hD : (prefixCoords (bProjectorPrefixCoords P)).D0_drop≠0)
    (hv : seamFifthV (seamFifthData P)≠0) : ContinuousAt seamInverseMVec P := by
  have hc:=seamFifthPack_continuousAt P hd hD hv
  have hp : (seam24Prefix (seamFifthPack P)).D0_drop≠0 := by
    unfold seamFifthPack
    rw [seamPack_prefix]
    exact hD
  exact (continuous_apply (6:Fin 8)).continuousAt.comp ((seam24Basis_continuousAt _ hp).comp hc)

theorem seamInverseWData_continuousAt (P : Mat33)
    (hd : (pivotBlock8 (shapePiv8 .product20) P).det≠0)
    (hD : (prefixCoords (bProjectorPrefixCoords P)).D0_drop≠0)
    (hv : seamFifthV (seamFifthData P)≠0) : ContinuousAt seamInverseWData P := by
  have hp:=bProjectorPrefixCoords_continuousAt hd
  have hM:=seamInverseM_continuousAt P hd hD hv
  have hT:=continuous_centeredTVec.continuousAt.comp hp
  have hY:ContinuousAt (fun Q:Mat33=>bCanonicalBasis Q 7) P :=
    (continuous_apply (7:Fin 8)).continuousAt.comp (bCanonicalBasis_continuousAt hd)
  have hPr : ContinuousAt (fun Q:Mat33=>vecProd32 (seamInverseMVec Q) (centeredTVec (bProjectorPrefixCoords Q))) P :=
    ContinuousAt.comp (f:=fun Q:Mat33=>(seamInverseMVec Q,centeredTVec (bProjectorPrefixCoords Q))) continuous_vecProd32.continuousAt (hM.prodMk hT)
  exact (continuous_aV2Frame.continuousAt.comp hp).prodMk
    ((seamWFrame_continuous.continuousAt.comp hp).prodMk (hM.prodMk (hY.sub hPr)))

theorem seamInverseUData_continuousAt (P : Mat33)
    (hd : (pivotBlock8 (shapePiv8 .product20) P).det≠0)
    (hD : (prefixCoords (bProjectorPrefixCoords P)).D0_drop≠0)
    (hv : seamFifthV (seamFifthData P)≠0)
    (hW : ContinuousAt seamInverseW P) : ContinuousAt seamInverseUData P := by
  have hp:=bProjectorPrefixCoords_continuousAt hd
  have hM:=seamInverseM_continuousAt P hd hD hv
  have hT:=continuous_centeredTVec.continuousAt.comp hp
  have hWf:=seamWFrame_continuous.continuousAt.comp hp
  have hTW : ContinuousAt seamInverseTplusW P :=
    hT.add (seamEdgeComp_continuous.continuousAt.comp (hWf.prodMk hW))
  have hY:ContinuousAt (fun Q:Mat33=>bCanonicalBasis Q 7) P :=
    (continuous_apply (7:Fin 8)).continuousAt.comp (bCanonicalBasis_continuousAt hd)
  have hPr : ContinuousAt (fun Q:Mat33=>vecProd32 (seamInverseMVec Q) (seamInverseTplusW Q)) P :=
    ContinuousAt.comp (f:=fun Q:Mat33=>(seamInverseMVec Q,seamInverseTplusW Q)) continuous_vecProd32.continuousAt (hM.prodMk hTW)
  exact (seamOldVec_continuous.continuousAt.comp (hp.prodMk hM)).prodMk
    ((seamUFrame_continuous.continuousAt.comp hp).prodMk (hTW.prodMk (hY.sub hPr)))

#print axioms seamInverseWData_continuousAt
#print axioms seamInverseUData_continuousAt
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart4

-- Source BFiniteReturnActualReadout
section PhysicalPart5
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Polynomial Matrix Filter Topology
noncomputable section
set_option maxHeartbeats 1000000

def finiteInverseP (P:Mat33) : PrefixParams := prefixCoords (bProjectorPrefixCoords P)
def finiteInverseM (P:Mat33) : ℝ[X] :=
  let z:=seamFifthData P
  let p:=finiteInverseP P
  let c:=finiteFifthC z
  genFiniteM p (seamFifthRho z) c (seamFifthS z+c*p.delta)
    (seamFifthX z+c*p.eps) (seamFifthL z)

def finiteInverseW (P:Mat33) : Fin 4→ℝ :=
  genSeamWRead (finiteInverseP P) (finiteInverseM P) (vecPoly32 (bCanonicalBasis P 7))
def finiteInverseU (P:Mat33) : Fin 5→ℝ :=
  genSeamURead (finiteInverseP P) (finiteInverseM P)
    (vecPoly32 (bCanonicalBasis P 7)) (finiteInverseW P)

def finiteInverseCoord (P:Mat33) : BFixedPrefixReturn :=
  let z:=seamFifthData P
  (![seamFifthRho z,finiteFifthC z,seamFifthS z,seamFifthX z],
    finiteFifthK z,finiteInverseU P,finiteInverseW P)

/-- Canonical final actual polynomial is literal sixth product plus the old
seven-space, with the latter exactly V plus scalar times the literal fifth. -/
theorem bFiniteCanonZ (n:Fin 25→ℝ) (h0:n 0=0) :
    ∃ c:ℝ,∃ q∈V_sub (centeredPrefixOfNorm n),
    vecPoly32 (bCanonicalBasis (normProj25 .product20 n) 7)=nb n 7+C c*nb n 6+q := by
  let p:=centeredPrefixOfNorm n
  have hr:=actual_last_canonical_div .product20 n
  change nb n 7-vecPoly32 (bCanonicalBasis (normProj25 .product20 n) 7)∈normPrefixSpan .product20 n 7 at hr
  have hV (r:ℝ[X]) (hm:r∈normPrefixSpan .product20 n 7) :
      ∃ d:ℝ,∃ q∈V_sub p,r=C d*nb n 6+q := by
    unfold normPrefixSpan at hm
    induction hm using Submodule.span_induction with
    | mem r hr =>
      obtain ⟨i,hi,rfl⟩:=hr
      by_cases h6:i=6
      · subst i; exact ⟨1,0,Submodule.zero_mem _,by simp⟩
      · have hi6:i.val<6:=by omega
        have hq:nb n i∈V_sub p:=by
          rw [←centered_normPrefix_eq .product20 n h0]
          exact bPrefix_basis_mem n 6 i hi6
        exact ⟨0,nb n i,hq,by simp⟩
    | zero => exact ⟨0,0,Submodule.zero_mem _,by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨a',q,hq,ha'⟩:=ha
      obtain ⟨b',r,hr,hb'⟩:=hb
      refine ⟨a'+b',q+r,Submodule.add_mem _ hq hr,?_⟩
      rw [ha',hb',map_add]; ring
    | smul a b _ hb =>
      obtain ⟨b',q,hq,hb'⟩:=hb
      refine ⟨a*b',a•q,Submodule.smul_mem _ _ hq,?_⟩
      rw [hb',map_mul]
      simp only [smul_eq_C_mul]; ring
  obtain ⟨d,q,hq,hqeq⟩:=hV _ hr
  refine ⟨-d,-q,Submodule.neg_mem _ hq,?_⟩
  rw [map_neg]
  linear_combination -hqeq

/-- Exact actual raw finite coordinate inversion, including c=0. The two
terminal Gram inverses use the true fixed old-space and fifth product. -/
theorem finiteInverse_actual (n:Fin 25→ℝ) (h0:n 0=0)
    (hD:(centeredPrefixOfNorm n).D0_drop≠0)
    (hK:K_drop (centeredPrefixOfNorm n) (centeredBL n)≠0)
    (hWY:genSeamW (centeredPrefixOfNorm n) (centeredB_Wcoeff n)≠
      C (centeredBRho n)*H_drop (centeredPrefixOfNorm n)+centeredBPsi n) :
    finiteInverseP (normProj25 .product20 n)=centeredPrefixOfNorm n ∧
    finiteInverseCoord (normProj25 .product20 n)=bReturnReadRaw n ∧
    finiteInverseM (normProj25 .product20 n)=nb n 6 := by
  let P:=normProj25 .product20 n
  let p:=centeredPrefixOfNorm n
  let ρ:=centeredBRho n
  let c:=centeredT4 n+n 14
  let s:=centeredT2 n+n 13-c*p.delta
  let x:=n 12-c*p.eps
  let l:Fin 3→ℝ:=![n 11,n 10,n 9]
  let u:=centeredB_Ucoeff n
  let w:=centeredB_Wcoeff n
  let k:=K_drop p (centeredBL n)
  let M:=genFiniteM p ρ c (s+c*p.delta) (x+c*p.eps) l
  have hp:finiteInverseP P=p:=by
    unfold finiteInverseP P p
    rw [bProjectorPrefixCoords_actual,bCenteredPrefix_zero n h0]
  have hψ:centeredBPsi n=C c*L0_drop p+eplusPoly 0 s x:=by
    unfold centeredBPsi s x c L0_drop eplusPoly
    simp only [map_add,map_sub,map_mul,map_zero,zero_mul,zero_add]
    ring
  have hM:nb n 6=M:=by
    rw [centered_B_fifth_identity n h0,hψ]
    unfold M genFiniteM
    rw [show C c*L0_drop p+eplusPoly 0 s x=eplusPoly c (s+c*p.delta) (x+c*p.eps) by
      unfold L0_drop eplusPoly; simp only [map_add,map_mul,map_zero,zero_mul,zero_add]; ring]
    rfl
  obtain ⟨q,hq,hqeq⟩:=centered_B_fifth_canonical n h0
  have hfifth:vecPoly32 (bCanonicalBasis P 6)=
    M_B_poly p ρ (C c*L0_drop p+eplusPoly 0 s x) (eplusPoly (l 0) (l 1) (l 2))+q:=by
    rw [hqeq,hψ,vecPoly32_polyToE32]
    · rfl
    · rw [show C c*L0_drop p+eplusPoly 0 s x=eplusPoly c (s+c*p.delta) (x+c*p.eps) by
          unfold L0_drop eplusPoly; simp only [map_add,map_mul,map_zero,zero_mul,zero_add]; ring]
      exact hasCap_add (hasCap_mono (by decide : 20≤32) (genFiniteM_cap p ρ c (s+c*p.delta) (x+c*p.eps) l).1)
        (hasCap_mono (by decide : 12≤32) (mem_V_sub_props p hq).1)
  let z:=seamFifthData P
  have hρLsv:=genSeam_finite_residual p hD ρ c s x l q hq
  have hρ:seamFifthRho z=ρ:=by unfold seamFifthRho z seamFifthData; rw [show prefixCoords (bProjectorPrefixCoords P)=p from hp,hfifth]; exact hρLsv.1
  have hl:seamFifthL z=l:=by unfold seamFifthL z seamFifthData; rw [show prefixCoords (bProjectorPrefixCoords P)=p from hp,hfifth]; exact hρLsv.2.1
  have hs:seamFifthS z=s:=by unfold seamFifthS z seamFifthData; rw [show prefixCoords (bProjectorPrefixCoords P)=p from hp,hfifth]; exact hρLsv.2.2.1
  have hx:seamFifthX z=x:=by unfold seamFifthX z seamFifthData; rw [show prefixCoords (bProjectorPrefixCoords P)=p from hp,hfifth]; exact hρLsv.2.2.2.1
  have hc:finiteFifthC z=c:=by unfold finiteFifthC z seamFifthData; rw [show prefixCoords (bProjectorPrefixCoords P)=p from hp,hfifth]; exact genFiniteCRead_exact p hD ρ c s x l q hq hK
  have hk:finiteFifthK z=k:=by
    unfold finiteFifthK genSeamLpolyRead z seamFifthData
    rw [show prefixCoords (bProjectorPrefixCoords P)=p from hp,hfifth,hρLsv.2.1]
    rfl
  have hMr:finiteInverseM P=M:=by
    change genFiniteM (finiteInverseP P) (seamFifthRho z) (finiteFifthC z)
      (seamFifthS z+finiteFifthC z*(finiteInverseP P).delta)
      (seamFifthX z+finiteFifthC z*(finiteInverseP P).eps) (seamFifthL z)=M
    rw [hp,hc,hρ,hs,hx,hl]
  obtain ⟨d,r,hr,hZ⟩:=bFiniteCanonZ n h0
  rw [centered_B_literal_Z n h0,hM] at hZ
  have hZ':vecPoly32 (bCanonicalBasis P 7)=genFiniteZ p ρ c (s+c*p.delta) (x+c*p.eps) l u w+C d*M+r:=hZ
  have hW:finiteInverseW P=w:=by
    unfold finiteInverseW; rw [hp,hMr,hZ']
    exact genFiniteWRead_exact p hD ρ c (s+c*p.delta) (x+c*p.eps) l hK u w d r hr
  have hWY':genSeamW p w≠genFiniteY p ρ c (s+c*p.delta) (x+c*p.eps):=by
    unfold genFiniteY
    have he:eplusPoly c (s+c*p.delta) (x+c*p.eps)=centeredBPsi n:=by
      rw [hψ]
      unfold L0_drop eplusPoly
      simp only [map_add,map_mul,map_zero,zero_mul,zero_add]; ring
    rw [he]
    exact hWY
  have hU:finiteInverseU P=u:=by
    unfold finiteInverseU; rw [hp,hMr,hZ',hW]
    exact genFiniteURead_exact p hD ρ c (s+c*p.delta) (x+c*p.eps) l hK u w hWY' d r hr
  refine ⟨hp,?_,hMr.trans hM.symm⟩
  unfold finiteInverseCoord
  change (![seamFifthRho z,finiteFifthC z,seamFifthS z,seamFifthX z],
    finiteFifthK z,finiteInverseU P,finiteInverseW P)=_
  rw [hρ,hc,hs,hx,hk,hU,hW]
  rfl

/-- Actual K readout has no K≠0 premise, so relative guard transport
back to approaching finite points is not circular. -/
theorem finiteInverseK_actual (n:Fin 25→ℝ) (h0:n 0=0)
    (hD:(centeredPrefixOfNorm n).D0_drop≠0) :
    finiteFifthK (seamFifthData (normProj25 .product20 n))=
      K_drop (centeredPrefixOfNorm n) (centeredBL n) := by
  let P:=normProj25 .product20 n
  let p:=centeredPrefixOfNorm n
  let ρ:=centeredBRho n
  let c:=centeredT4 n+n 14
  let s:=centeredT2 n+n 13-c*p.delta
  let x:=n 12-c*p.eps
  let l:Fin 3→ℝ:=![n 11,n 10,n 9]
  have hp:finiteInverseP P=p:=by
    unfold finiteInverseP P p
    rw [bProjectorPrefixCoords_actual,bCenteredPrefix_zero n h0]
  have hψ:centeredBPsi n=C c*L0_drop p+eplusPoly 0 s x:=by
    unfold centeredBPsi s x c L0_drop eplusPoly
    simp only [map_add,map_sub,map_mul,map_zero,zero_mul,zero_add]
    ring
  obtain ⟨q,hq,hqeq⟩:=centered_B_fifth_canonical n h0
  have hfifth:vecPoly32 (bCanonicalBasis P 6)=
    M_B_poly p ρ (C c*L0_drop p+eplusPoly 0 s x) (eplusPoly (l 0) (l 1) (l 2))+q:=by
    rw [hqeq,hψ,vecPoly32_polyToE32]
    · rfl
    · rw [show C c*L0_drop p+eplusPoly 0 s x=eplusPoly c (s+c*p.delta) (x+c*p.eps) by
          unfold L0_drop eplusPoly; simp only [map_add,map_mul,map_zero,zero_mul,zero_add]; ring]
      exact hasCap_add (hasCap_mono (by decide : 20≤32) (genFiniteM_cap p ρ c (s+c*p.delta) (x+c*p.eps) l).1)
        (hasCap_mono (by decide : 12≤32) (mem_V_sub_props p hq).1)
  let z:=seamFifthData P
  have hρLsv:=genSeam_finite_residual p hD ρ c s x l q hq
  have hl:seamFifthL z=l:=by
    unfold seamFifthL z seamFifthData
    rw [show prefixCoords (bProjectorPrefixCoords P)=p from hp,hfifth]
    exact hρLsv.2.1
  change finiteFifthK z=K_drop p (centeredBL n)
  unfold finiteFifthK genSeamLpolyRead z seamFifthData
  rw [show prefixCoords (bProjectorPrefixCoords P)=p from hp,
    hfifth,hρLsv.2.1]
  rfl

/-- Actual W readout is already exact with only the true K≠0 guard.
This discharges W−Y of approaching raw points before using the U inverse. -/
theorem finiteInverseW_actual (n:Fin 25→ℝ) (h0:n 0=0)
    (hD:(centeredPrefixOfNorm n).D0_drop≠0)
    (hK:K_drop (centeredPrefixOfNorm n) (centeredBL n)≠0) :
    (finiteInverseCoord (normProj25 .product20 n)).1=(bReturnReadRaw n).1 ∧
    finiteInverseW (normProj25 .product20 n)=centeredB_Wcoeff n := by
  let P:=normProj25 .product20 n
  let p:=centeredPrefixOfNorm n
  let ρ:=centeredBRho n
  let c:=centeredT4 n+n 14
  let s:=centeredT2 n+n 13-c*p.delta
  let x:=n 12-c*p.eps
  let l:Fin 3→ℝ:=![n 11,n 10,n 9]
  let u:=centeredB_Ucoeff n
  let w:=centeredB_Wcoeff n
  let M:=genFiniteM p ρ c (s+c*p.delta) (x+c*p.eps) l
  have hp:finiteInverseP P=p:=by
    unfold finiteInverseP P p
    rw [bProjectorPrefixCoords_actual,bCenteredPrefix_zero n h0]
  have hψ:centeredBPsi n=C c*L0_drop p+eplusPoly 0 s x:=by
    unfold centeredBPsi s x c L0_drop eplusPoly
    simp only [map_add,map_sub,map_mul,map_zero,zero_mul,zero_add]
    ring
  have hM:nb n 6=M:=by
    rw [centered_B_fifth_identity n h0,hψ]
    unfold M genFiniteM
    rw [show C c*L0_drop p+eplusPoly 0 s x=eplusPoly c (s+c*p.delta) (x+c*p.eps) by
      unfold L0_drop eplusPoly; simp only [map_add,map_mul,map_zero,zero_mul,zero_add]; ring]
    rfl
  obtain ⟨q,hq,hqeq⟩:=centered_B_fifth_canonical n h0
  have hfifth:vecPoly32 (bCanonicalBasis P 6)=
    M_B_poly p ρ (C c*L0_drop p+eplusPoly 0 s x) (eplusPoly (l 0) (l 1) (l 2))+q:=by
    rw [hqeq,hψ,vecPoly32_polyToE32]
    · rfl
    · rw [show C c*L0_drop p+eplusPoly 0 s x=eplusPoly c (s+c*p.delta) (x+c*p.eps) by
          unfold L0_drop eplusPoly; simp only [map_add,map_mul,map_zero,zero_mul,zero_add]; ring]
      exact hasCap_add (hasCap_mono (by decide : 20≤32) (genFiniteM_cap p ρ c (s+c*p.delta) (x+c*p.eps) l).1)
        (hasCap_mono (by decide : 12≤32) (mem_V_sub_props p hq).1)
  let z:=seamFifthData P
  have hρLsv:=genSeam_finite_residual p hD ρ c s x l q hq
  have hρ:seamFifthRho z=ρ:=by unfold seamFifthRho z seamFifthData; rw [show prefixCoords (bProjectorPrefixCoords P)=p from hp,hfifth]; exact hρLsv.1
  have hl:seamFifthL z=l:=by unfold seamFifthL z seamFifthData; rw [show prefixCoords (bProjectorPrefixCoords P)=p from hp,hfifth]; exact hρLsv.2.1
  have hs:seamFifthS z=s:=by unfold seamFifthS z seamFifthData; rw [show prefixCoords (bProjectorPrefixCoords P)=p from hp,hfifth]; exact hρLsv.2.2.1
  have hx:seamFifthX z=x:=by unfold seamFifthX z seamFifthData; rw [show prefixCoords (bProjectorPrefixCoords P)=p from hp,hfifth]; exact hρLsv.2.2.2.1
  have hc:finiteFifthC z=c:=by unfold finiteFifthC z seamFifthData; rw [show prefixCoords (bProjectorPrefixCoords P)=p from hp,hfifth]; exact genFiniteCRead_exact p hD ρ c s x l q hq hK
  have hMr:finiteInverseM P=M:=by
    change genFiniteM (finiteInverseP P) (seamFifthRho z) (finiteFifthC z)
      (seamFifthS z+finiteFifthC z*(finiteInverseP P).delta)
      (seamFifthX z+finiteFifthC z*(finiteInverseP P).eps) (seamFifthL z)=M
    rw [hp,hc,hρ,hs,hx,hl]
  obtain ⟨d,r,hr,hZ⟩:=bFiniteCanonZ n h0
  rw [centered_B_literal_Z n h0,hM] at hZ
  have hZ':vecPoly32 (bCanonicalBasis P 7)=genFiniteZ p ρ c (s+c*p.delta) (x+c*p.eps) l u w+C d*M+r:=hZ
  have hW:finiteInverseW P=w:=by
    unfold finiteInverseW; rw [hp,hMr,hZ']
    exact genFiniteWRead_exact p hD ρ c (s+c*p.delta) (x+c*p.eps) l hK u w d r hr
  refine ⟨?_,hW⟩
  change (![seamFifthRho z,finiteFifthC z,seamFifthS z,seamFifthX z]:Fin 4→ℝ)=(bReturnReadRaw n).1
  rw [hρ,hc,hs,hx]
  rfl

#print axioms finiteInverseK_actual
#print axioms finiteInverseW_actual
#print axioms bFiniteCanonZ
#print axioms finiteInverse_actual
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart5
