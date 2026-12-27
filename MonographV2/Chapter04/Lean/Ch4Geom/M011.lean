module
public import Ch4Geom.M010
public import Ch4Geom.M008

-- Source DropUnion.BUpperSixLinear
section PhysicalPart1
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section
set_option maxHeartbeats 1000000

lemma shiftVec32_add (t:ℝ) (x y:E32) : shiftVec32 t (x+y)=shiftVec32 t x+shiftVec32 t y := by
  change polyToE32 (bShiftLin t (vecPoly32 (x+y)))=polyToE32 (bShiftLin t (vecPoly32 x))+polyToE32 (bShiftLin t (vecPoly32 y))
  rw [vecPoly32_add,map_add,map_add]

lemma shiftVec32_smul (t c:ℝ) (x:E32) : shiftVec32 t (c • x)=c • shiftVec32 t x := by
  change polyToE32 (bShiftLin t (vecPoly32 (c • x)))=c • polyToE32 (bShiftLin t (vecPoly32 x))
  rw [vecPoly32_smul,map_smul,map_smul]

lemma upperSixVec_add (p:Fin 8→ℝ) (x y:E32) : upperSixVec p (x+y)=upperSixVec p x+upperSixVec p y := by
  ext i
  simp only [upperSixVec,Pi.add_apply]
  ring

lemma upperSixVec_smul (p:Fin 8→ℝ) (c:ℝ) (x:E32) : upperSixVec p (c • x)=c • upperSixVec p x := by
  ext i
  simp only [upperSixVec,Pi.smul_apply,smul_eq_mul]
  ring

def bActualUpperSixLin (P:Mat33) : E32 →ₗ[ℝ] (Fin 6→ℝ) where
  toFun := bActualUpperSix P
  map_add' x y := by unfold bActualUpperSix; rw [shiftVec32_add,upperSixVec_add]
  map_smul' c x := by unfold bActualUpperSix; rw [RingHom.id_apply,shiftVec32_smul,upperSixVec_smul]

lemma bActualUpperSixLin_apply (P:Mat33) (x:E32) : bActualUpperSixLin P x=bActualUpperSix P x := rfl

theorem bActualUpperSix_cross_vec_zero (t:Rank32.Shape) (u:Fin 25→ℝ)
    (hd : (pivotBlock8 (shapePiv8 .product20) (normProj25 t u)).det≠0) {x:E32}
    (hx:x∈normVecProd6 t u) : bActualUpperSixLin (normProj25 t u) x=0 := by
  obtain ⟨P,hP,rfl⟩ := hx
  exact bActualUpperSix_cross_zero t u hd hP

#print axioms bActualUpperSixLin_apply
#print axioms bActualUpperSix_cross_vec_zero
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart1

-- Source DropUnion.BActualHigherExclusion
section PhysicalPart2
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

theorem actual_B_no_higher_approach_upperSix (t : Rank32.Shape) (u0 : Fin 25→ℝ)
    (ht:t≠.square16) (hhigh:wirePivotDeg .product20 6 < wirePivotDeg t 6)
    (hinj : ∀ x:E32,x∈firstBasisSpan8 (normBasis25 .product20 u0) (if t=.product20 then 6 else 5) →
      x 0=0 → bActualUpperSixLin (normProj25 .product20 u0) (vecProd32 (pivotReadBasis8 (shapePiv8 .product20) (normProj25 .product20 u0) 6) x)=0 →
      x=0)
    (u : ℕ→Fin 25→ℝ) (hP:Tendsto (fun i=>normProj25 t (u i)) atTop (𝓝 (normProj25 .product20 u0))) : False := by
  let P0 := normProj25 .product20 u0
  let d := shapePiv8 .product20
  let B0 := pivotReadBasis8 d P0
  let B := fun i=>pivotReadBasis8 d (normProj25 t (u i))
  have hPivot := pivotBlock_eventually_nonzero d hP (actual_norm_pivot_det .product20 u0)
  have hB : Tendsto B atTop (𝓝 B0) :=
    (pivotReadBasis8_continuousAt d (actual_norm_pivot_det .product20 u0)).tendsto.comp hP
  obtain ⟨N,hN⟩ := eventually_atTop.mp hPivot
  let v := fun n=>u (n+N)
  let M := fun n=>B (n+N) 6
  let Y := fun n=>B (n+N) 7
  let L := fun n=>polyToE32 (highPartner t (v n))
  let ann := fun n=>bActualUpperSixLin (normProj25 t (v n))
  let mulOp := fun n=>vecProd32Lin (M n)
  let W := {x:E32 | x∈firstBasisSpan8 (normBasis25 .product20 u0) (if t=.product20 then 6 else 5) ∧ x 0=0}
  let c := fun n=>M n (shapePiv8 t 6)
  have hshift : Tendsto (fun n:ℕ=>n+N) atTop atTop := tendsto_add_atTop_nat N
  have hMv : Tendsto M atTop (𝓝 (B0 6)) := (continuous_apply (6:Fin 8)).continuousAt.tendsto.comp (hB.comp hshift)
  have hYv : Tendsto Y atTop (𝓝 (B0 7)) := (continuous_apply (7:Fin 8)).continuousAt.tendsto.comp (hB.comp hshift)
  have hM0 : B0 6 (shapePiv8 t 6)=0 := centerFifth_cap .product20 u0 _ hhigh
  have hc : Tendsto c atTop (𝓝 0) := by
    have hh := (continuous_apply (shapePiv8 t 6)).continuousAt.tendsto.comp hMv
    rw [hM0] at hh; exact hh
  have hyBound : ∃ C:ℝ,∀ n k,|Y n k|≤C := by
    have hb := Metric.isBounded_range_of_tendsto Y hYv
    obtain ⟨C,hC⟩ := (Metric.isBounded_iff_subset_closedBall (0:E32)).mp hb
    refine ⟨C,fun n k=>?_⟩
    have h := hC (Set.mem_range_self n)
    rw [Metric.mem_closedBall,dist_zero_right] at h
    exact (Real.norm_eq_abs _ ▸ norm_le_pi_norm (Y n) k).trans h
  obtain ⟨CY,hCY⟩ := hyBound
  have hLnorm : ∀ n,1≤normSq33 (L n) := fun n=>highPartner_norm_lower t (v n) ht
  have hann' : ∀ k:Fin 33,Tendsto (fun n=>ann n (ebasis k)) atTop (𝓝 (bActualUpperSixLin P0 (ebasis k))) := by
    intro k
    have hp : Tendsto (fun n=>(normProj25 t (v n),ebasis k)) atTop (𝓝 (P0,ebasis k)) := (hP.comp hshift).prodMk_nhds tendsto_const_nhds
    change Tendsto (fun n=>bActualUpperSix (normProj25 t (v n)) (ebasis k)) atTop (𝓝 (bActualUpperSix P0 (ebasis k)))
    have hf : ContinuousAt (fun z : Mat33×E32=>bActualUpperSix z.1 z.2) (P0,ebasis k) := bActualUpperSix_continuousAt (actual_norm_pivot_det .product20 u0) (ebasis k)
    have hfg : Tendsto (fun z : Mat33×E32=>bActualUpperSix z.1 z.2) (𝓝 (P0,ebasis k)) (𝓝 (bActualUpperSix P0 (ebasis k))) := hf
    exact Filter.Tendsto.comp (f := fun n : ℕ=>(normProj25 t (v n),ebasis k)) (g := fun z : Mat33×E32=>bActualUpperSix z.1 z.2) hfg hp
  have hmul : ∀ k:Fin 33,Tendsto (fun n=>mulOp n (ebasis k)) atTop (𝓝 (vecProd32Lin (B0 6) (ebasis k))) := by
    intro k
    have hh : Continuous (fun x:E32=>vecProd32 x (ebasis k)) := by
      have hp : Continuous (fun x:E32=>(x,ebasis k)) := continuous_id.prodMk continuous_const
      change Continuous ((fun z:E32×E32=>vecProd32 z.1 z.2) ∘ (fun x:E32=>(x,ebasis k)))
      exact continuous_vecProd32.comp hp
    exact hh.continuousAt.tendsto.comp hMv
  have hrel : ∀ n,ann n (c n • Y n-mulOp n (L n))=0 := by
    intro n
    have hdet := hN (n+N) (by omega)
    obtain ⟨m,y,hm,hy,hmcap,hycap,hcne,hy32,hrel'⟩ :=
      actual_pivot_collapse_witness .product20 t (v n) ht hdet
    change polyToE32 m=M n at hm
    change polyToE32 y=Y n at hy
    have hc' : c n=m.coeff (wirePivotDeg t 6) := by
      change M n (shapePiv8 t 6)=m.coeff (wirePivotDeg t 6)
      rw [←hm]
      rfl
    have hmap : polyToE32 (C (m.coeff (wirePivotDeg t 6))*y-m*highPartner t (v n))∈normVecProd6 t (v n) :=
      ⟨_,hrel',rfl⟩
    rw [map_sub,←poly_smul,map_smul,hy] at hmap
    rw [←vecProd32_poly m (highPartner t (v n))
      (hasCap_mono ((wirePolyBasis35_triangular t 0).2.1 6) hmcap)
      (hasCap_mono (Nat.sub_le _ _) (highPartner_monic_cap t (v n) ht).1),hm,←hc'] at hmap
    exact bActualUpperSix_cross_vec_zero t (v n) hdet hmap
  have hLlim : ∀ (φ : ℕ→ℕ) (z:E32),StrictMono φ →
      Tendsto (fun n=>(norm33 (L (φ n)))⁻¹ • L (φ n)) atTop (𝓝 z) → z∈W := by
    intro φ z hφ hz
    have hh : Tendsto (fun n=>normProj25 t (v (φ n))) atTop (𝓝 (normProj25 .product20 u0)) :=
      (hP.comp hshift).comp hφ.tendsto_atTop
    obtain ⟨hc0,hpref⟩ := actual_partner_limit .product20 t u0 ht (fun n=>v (φ n)) (fun n=>(norm33 (L (φ n)))⁻¹) z hh hz
    exact ⟨hpref,hc0⟩
  have h_inj : ∀ x∈W,bActualUpperSixLin P0 (vecProd32Lin (B0 6) x)=0 → x=0 := by
    rintro x ⟨hx,hx0⟩ h
    exact hinj x hx hx0 h
  exact pivot_collapse_exclusion hc hCY hLnorm hLlim hann' hmul hrel h_inj

#print axioms actual_B_no_higher_approach_upperSix
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart2

-- Source DropUnion.ACenteredNormalIdentity
section PhysicalPart3
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section

def centeredT8 (u : Fin 25→ℝ) := u 5*u 1+u 8
def centeredT4 (u : Fin 25→ℝ) := u 5*u 7+u 4*u 3
def centeredT2 (u : Fin 25→ℝ) := u 4*u 6

def centeredPrefixOfNorm (u : Fin 25→ℝ) : PrefixParams :=
  ⟨u 1,u 2,u 3,u 1+u 5,u 2+u 4,
    u 5*u 8+u 7+u 4*u 2-centeredT8 u*u 1,
    u 4*u 8+u 6+u 5*u 3-centeredT8 u*u 2,
    u 5*u 6+u 4*u 7-centeredT8 u*u 3⟩

lemma centered_normQ (s : Rank32.Shape) (u : Fin 25→ℝ) (hu : u 0=0) :
    normQ s u=Q_poly := by rw [normQ_eq,hu,map_zero,zero_mul,add_zero]; rfl

lemma centered_normH (s : Rank32.Shape) (u : Fin 25→ℝ) (hu : u 0=0) :
    normH s u=H_drop (centeredPrefixOfNorm u) := by
  rw [normH_eq,centered_normQ _ _ hu,normX_eq,normS_eq]
  unfold H_drop centeredPrefixOfNorm Q_poly
  ring

lemma centered_normT (s : Rank32.Shape) (u : Fin 25→ℝ) (hu : u 0=0) :
    normT s u=T_drop (centeredPrefixOfNorm u)+C (centeredT8 u)*H_drop (centeredPrefixOfNorm u)+
      C (centeredT4 u)*Q_poly+C (centeredT2 u)*S_poly := by
  rw [normT_eq,centered_normQ _ _ hu,centered_normH _ _ hu,normX_eq,normS_eq]
  unfold T_drop H_drop centeredPrefixOfNorm centeredT8 centeredT4 centeredT2 PrefixParams.g
    PrefixParams.delta PrefixParams.eps Q_poly S_poly
  simp only [map_add,map_sub,map_mul]; ring

theorem centered_normPrefix_eq (s : Rank32.Shape) (u : Fin 25→ℝ) (hu : u 0=0) :
    normPrefixPoly6 s u=V_sub (centeredPrefixOfNorm u) := by
  rw [normPrefixPoly6_eq_span]
  let p := centeredPrefixOfNorm u
  have hH : normH s u=H_drop p := centered_normH s u hu
  have hT : normT s u=T_drop p+C (centeredT8 u)*H_drop p+C (centeredT4 u)*Q_poly+C (centeredT2 u)*S_poly :=
    centered_normT s u hu
  have hX := normX_eq s u
  have hS : normS s u=S_poly := by rw [normS_eq,S_poly,pow_two]
  have hQ := centered_normQ s u hu
  let V := Submodule.span ℝ (Set.range (normBasis6 s u))
  let W := V_sub p
  have hV : ∀ i:Fin 6,normBasis6 s u i∈V := fun i=>Submodule.subset_span ⟨i,rfl⟩
  have hW : ∀ i:Fin 6,vBasis p i∈W := fun i=>Submodule.subset_span ⟨i,rfl⟩
  change V=W
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact hW 0
    · change normX s u∈W; rw [hX]; exact hW 1
    · change normS s u∈W; rw [hS]; exact hW 2
    · change normQ s u∈W; rw [hQ]; exact hW 3
    · change normH s u∈W; rw [hH]; exact hW 4
    · change normT s u∈W
      rw [hT,←poly_smul,←poly_smul,←poly_smul]
      exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (hW 5)
        (Submodule.smul_mem _ _ (hW 4))) (Submodule.smul_mem _ _ (hW 3)))
          (Submodule.smul_mem _ _ (hW 2))
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact hV 0
    · change X∈V; rw [←hX]; exact hV 1
    · change S_poly∈V; rw [←hS]; exact hV 2
    · change Q_poly∈V; rw [←hQ]; exact hV 3
    · change H_drop p∈V; rw [←hH]; exact hV 4
    · have he : T_drop p=normT s u-C (centeredT8 u)*normH s u-C (centeredT4 u)*normQ s u-
        C (centeredT2 u)*normS s u := by rw [hT,hH,hQ,hS]; ring
      change T_drop p∈V
      rw [he,←poly_smul,←poly_smul,←poly_smul]
      exact Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _ (hV 5)
        (Submodule.smul_mem _ _ (hV 4))) (Submodule.smul_mem _ _ (hV 3)))
          (Submodule.smul_mem _ _ (hV 2))

def centeredAshift (u : Fin 25→ℝ) :=
  eplusPoly (centeredT4 u+u 13) (centeredT2 u+u 12) (u 11)
def centeredAomega (u:Fin 25→ℝ) := centeredT8 u+u 14

lemma centered_A_fifth_identity (u : Fin 25→ℝ) (hu : u 0=0) :
    normPolyBasis25 .square16 u 6=
      M_A_poly (centeredPrefixOfNorm u) (u 10) (u 9) (centeredAomega u) (centeredAshift u) := by
  change (normQ .square16 u+C (u 9)*normX .square16 u+C (u 10)*normS .square16 u)*
    (normT .square16 u+C (u 11)*normX .square16 u+C (u 12)*normS .square16 u+
      C (u 13)*normQ .square16 u+C (u 14)*normH .square16 u)=_
  rw [centered_normQ _ _ hu,normX_eq,normS_eq,centered_normT _ _ hu,centered_normH _ _ hu]
  unfold M_A_poly centeredAomega centeredAshift monicQuartic eplusPoly S_poly
  simp only [map_add]
  ring

lemma canonical_centered_A_fifth (u : Fin 25→ℝ) (hu : u 0=0) :
    ∃ w∈V_sub (centeredPrefixOfNorm u),
      pivotReadBasis8 (shapePiv8 .square16) (normProj25 .square16 u) 6=
      polyToE32 (M_A_poly (centeredPrefixOfNorm u) (u 10) (u 9) (centeredAomega u) (centeredAshift u)+w) := by
  let s := Rank32.Shape.square16
  let B := pivotReadBasis8 (shapePiv8 s) (normProj25 s u)
  have hd := actual_norm_pivot_det s u
  have hb : B 6∈subspaceOfProj (normProj25 s u) := by
    rw [mem_subspaceOfProj_iff]
    exact pivotReadBasis8_fixes _ (normProj25_frame_fixes s u).1 _
  obtain ⟨v,hv,c,d,he,hd'⟩ := norm_range_representation s u hb
  have h032 : B 6 (Fin.last 32)=0 := by
    dsimp only [B]; rw [←shapePiv_last s,pivotReadBasis8_coords _ hd]; norm_num
  rw [h032] at hd'
  subst d
  simp only [map_zero,zero_mul,add_zero] at he
  have h16 : B 6 (shapePiv8 s 6)=1 := by
    dsimp only [B]; rw [pivotReadBasis8_coords _ hd]; simp
  have hc : c=1 := by
    have hh := congrFun he (shapePiv8 s 6)
    change B 6 (shapePiv8 s 6)=(v+C c*normPolyBasis25 s u 6).coeff (wirePivotDeg s 6) at hh
    rw [h16,Polynomial.coeff_add,Polynomial.coeff_C_mul,(normPolyBasis25_triangular s u 6).2,
      normPrefixPoly6_cap12 s u hv _ (by decide),mul_one,zero_add] at hh
    exact hh.symm
  subst c
  have hv' : v∈V_sub (centeredPrefixOfNorm u) := centered_normPrefix_eq s u hu ▸ hv
  refine ⟨v,hv',?_⟩
  change B 6=_
  rw [he,map_one,one_mul,add_comm]
  dsimp only [s]
  rw [centered_A_fifth_identity u hu]

/-- Actual centered A normal form, with all original rank/injection guards reduced to
the explicit original D0, h+a-d0, D(a,b) polynomials. No chart-identification input
remains on the centered slice. -/
theorem centered_A_normal_no_higher (u0:Fin 25→ℝ) (hu:u0 0=0)
    (hD:(centeredPrefixOfNorm u0).D0_drop≠0)
    (hOm:(centeredPrefixOfNorm u0).h+u0 10-(centeredPrefixOfNorm u0).d0≠0)
    (hDab:(centeredPrefixOfNorm u0).D_guard (u0 10) (u0 9)≠0)
    (t:Rank32.Shape) (ht:t≠.square16) (u:ℕ→Fin 25→ℝ)
    (hlim:Tendsto (fun i=>normProj25 t (u i)) atTop (𝓝 (normProj25 .square16 u0))) : False := by
  obtain ⟨w,hw,hM⟩ := canonical_centered_A_fifth u0 hu
  exact centered_A_no_higher_approach u0 (centeredPrefixOfNorm u0) (u0 10) (u0 9) (centeredAomega u0)
    ((mem_EPlus_iff _).mpr ⟨_,_,_,rfl⟩) hw (centered_normPrefix_eq _ _ hu) hM hD hOm hDab t ht u hlim

#print axioms centered_normPrefix_eq
#print axioms centered_A_normal_no_higher
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart3

-- Source DropUnion.BCenteredFiniteGuard
section PhysicalPart4
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section
set_option maxHeartbeats 1000000

lemma bCenteredPrefix_zero (u:Fin 25→ℝ) (hu:u 0=0) : bCenteredPrefix u=centeredPrefixOfNorm u := by
  have ht : bCenter u=0 := by simp [bCenter,hu]
  simp [bCenteredPrefix,centeredPrefixOfNorm,bCenteredH,bCenteredB,bCenteredChi,bCenterDelta,bCenterEps,bCenterR4,bCenterR2,bCenterR1,bCenteredH4,bCenteredH2,bCenteredH1,bCenterL0,bCenterT8,centeredT8,ht]
  exact ⟨by ring,by ring,Or.inl (by ring)⟩


lemma bCentered_shift_zero (u:Fin 25→ℝ) (hu:u 0=0) : bCenter u=0 := by simp [bCenter,hu]

def centeredBL (u:Fin 25→ℝ) := eplusPoly (u 11) (u 10) (u 9)
def centeredBPsi (u:Fin 25→ℝ) := eplusPoly (centeredT4 u+u 14) (centeredT2 u+u 13) (u 12)
def centeredBRho (u:Fin 25→ℝ) := centeredT8 u+u 15

lemma centered_B_fifth_identity (u:Fin 25→ℝ) (hu:u 0=0) : nb u 6=
    M_B_poly (centeredPrefixOfNorm u) (centeredBRho u) (centeredBPsi u) (centeredBL u) := by
  change (normH .product20 u+C (u 9)*normX .product20 u+C (u 10)*normS .product20 u+C (u 11)*normQ .product20 u)*
    (normT .product20 u+C (u 12)*normX .product20 u+C (u 13)*normS .product20 u+C (u 14)*normQ .product20 u+C (u 15)*normH .product20 u)=_
  rw [centered_normQ _ _ hu,normX_eq,normS_eq,centered_normT _ _ hu,centered_normH _ _ hu]
  unfold M_B_poly centeredBRho centeredBPsi centeredBL eplusPoly S_poly
  simp only [map_add]
  ring

lemma centered_B_prefix5 (u:Fin 25→ℝ) (hu:u 0=0) : normPrefixSpan .product20 u 5=V8_sub (centeredPrefixOfNorm u) := by
  unfold normPrefixSpan V8_sub
  congr 1
  ext x
  constructor
  · rintro ⟨j,hj,rfl⟩
    refine ⟨⟨j.val,hj⟩,?_⟩
    fin_cases j
    · rfl
    · rfl
    · change S_poly=normS .product20 u; rw [normS_eq,S_poly,pow_two]
    · exact (centered_normQ _ _ hu).symm
    · exact (centered_normH _ _ hu).symm
    · norm_num at hj
    · norm_num at hj
    · norm_num at hj
  · rintro ⟨j,rfl⟩
    refine ⟨⟨j.val,by omega⟩,j.isLt,?_⟩
    fin_cases j
    · rfl
    · rfl
    · change S_poly=normS .product20 u; rw [normS_eq,S_poly,pow_two]
    · exact (centered_normQ _ _ hu).symm
    · exact (centered_normH _ _ hu).symm

lemma V8_sub_const0_plus (p:PrefixParams) {x:ℝ[X]} (hx:x∈V8_sub p) (h0:x.coeff 0=0) : x∈V8Plus_sub p := by
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hx
  have hz : c 0=0 := by
    have hh := congrArg (fun z:ℝ[X]=>z.coeff 0) hc
    rw [coeff_sum_finset,Finset.sum_eq_single (0:Fin 5)] at hh
    · change (c 0 • (1:ℝ[X])).coeff 0=x.coeff 0 at hh
      rw [poly_coeff_smul,AddMonoidAlgebra.coeff_one_zero,mul_one,h0] at hh
      exact hh
    · intro i _ hi
      rw [poly_coeff_smul]
      have hzero : (v8Basis p i).coeff 0=0 := by
        fin_cases i <;> simp_all [v8Basis,H_drop,Q_poly,S_poly,coeff_zero_eq_eval_zero]
      rw [hzero,mul_zero]
    · simp
  rw [←hc]
  apply Submodule.sum_mem
  intro i _
  by_cases hi : i=0
  · subst i; rw [hz,zero_smul]; exact Submodule.zero_mem _
  have hmem : v8Basis p i∈V8Plus_sub p := by
    fin_cases i
    · exact (hi rfl).elim
    · exact Submodule.subset_span ⟨0,rfl⟩
    · exact Submodule.subset_span ⟨1,rfl⟩
    · exact Submodule.subset_span ⟨2,rfl⟩
    · exact Submodule.subset_span ⟨3,rfl⟩
  exact Submodule.smul_mem _ _ hmem

lemma centered_B_fifth_canonical (u:Fin 25→ℝ) (hu:u 0=0) :
    ∃ w∈V_sub (centeredPrefixOfNorm u),bCanonicalBasis (normProj25 .product20 u) 6=
      polyToE32 (M_B_poly (centeredPrefixOfNorm u) (centeredBRho u) (centeredBPsi u) (centeredBL u)+w) := by
  let B := bCanonicalBasis (normProj25 .product20 u) 6
  let q := nb u 6-vecPoly32 B
  have hq : q∈normPrefixPoly6 .product20 u := bCanonical_poly_lower_diff u 6 (by decide)
  rw [centered_normPrefix_eq .product20 u hu] at hq
  refine ⟨-q,Submodule.neg_mem _ hq,?_⟩
  rw [←centered_B_fifth_identity u hu]
  change B=polyToE32 (nb u 6 + -(nb u 6-vecPoly32 B))
  have he : nb u 6 + -(nb u 6-vecPoly32 B)=vecPoly32 B := by abel
  rw [he,polyToE32_vecPoly32]

lemma bActualUpperSix_centered_poly (u:Fin 25→ℝ) (hu:u 0=0) {P:ℝ[X]} (hP:HasCap 32 P) :
    bActualUpperSixLin (normProj25 .product20 u) (polyToE32 P)=upperSixTest (centeredPrefixOfNorm u) P := by
  rw [bActualUpperSixLin_apply]
  unfold bActualUpperSix
  rw [bProjectorCenter_actual,bCentered_shift_zero u hu,shiftVec32_poly _ hP,map_zero,add_zero,comp_X,upperSixVec_actual,bProjectorPrefixCoords_actual,bCenteredPrefix_zero u hu,vecPoly32_polyToE32 hP]

#print axioms centered_B_fifth_identity
#print axioms centered_B_fifth_canonical
#print axioms bActualUpperSix_centered_poly
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart4

-- Source DropUnion.BCenteredFiniteExclusion
section PhysicalPart5
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section
set_option maxHeartbeats 1000000

/-- Original centered finite ordinary B locus; excludes higher C approach even when D₀=0. -/
theorem centered_B_normal_no_C (u0 : Fin 25→ℝ) (hu:u0 0=0)
    (hK : K_drop (centeredPrefixOfNorm u0) (centeredBL u0)≠0)
    (u : ℕ→Fin 25→ℝ)
    (hlim : Tendsto (fun i=>normProj25 .product24 (u i)) atTop (𝓝 (normProj25 .product20 u0))) : False := by
  apply actual_B_no_higher_approach_upperSix .product24 u0 (by decide) (by decide) _ u hlim
  intro x hx hx0 hann
  let p := centeredPrefixOfNorm u0
  let M := M_B_poly p (centeredBRho u0) (centeredBPsi u0) (centeredBL u0)
  let z := vecPoly32 x
  have hz5 : z∈normPrefixSpan .product20 u0 5 := vecPoly32_mem_prefix hx
  have hz6 : z∈normPrefixPoly6 .product20 u0 := by
    apply (show normPrefixSpan .product20 u0 5≤normPrefixPoly6 .product20 u0 from Submodule.span_mono ?_) hz5
    rintro _ ⟨j,hj,rfl⟩; exact ⟨j,by omega,rfl⟩
  have hzcap := normPrefixPoly6_cap12 .product20 u0 hz6
  have hzV : z∈V_sub p := centered_normPrefix_eq .product20 u0 hu ▸ hz6
  have hz8 : z∈V8_sub p := centered_B_prefix5 u0 hu ▸ hz5
  have hz0 : z.coeff 0=0 := (vecPoly32_coeff x 0).trans hx0
  have hzPlus := V8_sub_const0_plus p hz8 hz0
  obtain ⟨w,hw,hM⟩ := centered_B_fifth_canonical u0 hu
  change bCanonicalBasis (normProj25 .product20 u0) 6=polyToE32 (M+w) at hM
  have hMcap : HasCap 20 M := by
    change HasCap 20 (M_B_poly p (centeredBRho u0) (centeredBPsi u0) (centeredBL u0))
    rw [←centered_B_fifth_identity u0 hu]
    exact (normPolyBasis25_triangular .product20 u0 6).1
  have hsum := hasCap_add hMcap (hasCap_mono (by decide : 12≤20) (mem_V_sub_props p hw).1)
  have hp32 := hasCap_mul hsum hzcap
  change bActualUpperSixLin (normProj25 .product20 u0) (vecProd32 (bCanonicalBasis (normProj25 .product20 u0) 6) x)=0 at hann
  rw [hM,←polyToE32_vecPoly32 x] at hann
  change bActualUpperSixLin (normProj25 .product20 u0) (vecProd32 (polyToE32 (M+w)) (polyToE32 z))=0 at hann
  rw [vecProd32_poly _ _ (hasCap_mono (by decide : 20≤32) hsum) (hasCap_mono (by decide : 12≤32) hzcap),bActualUpperSix_centered_poly u0 hu hp32,add_mul,map_add] at hann
  have hwz : w*z∈V2_sub p := Submodule.subset_span ⟨w,hw,z,hzV,rfl⟩
  rw [upperSixTest_vanishes_on_V2 p hwz,add_zero] at hann
  have hpsi : centeredBPsi u0∈EPlus_sub := (mem_EPlus_iff _).mpr ⟨_,_,_,rfl⟩
  have hL : centeredBL u0∈EPlus_sub := (mem_EPlus_iff _).mpr ⟨_,_,_,rfl⟩
  have hz0' := B_upperSix_mul_injective p hpsi hL hK hzPlus hann
  have hzx := congrArg polyToE32 hz0'
  rw [map_zero,polyToE32_vecPoly32] at hzx
  exact hzx

#print axioms centered_B_normal_no_C
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart5

-- Source DropUnion.BoundaryRank17
section PhysicalPart6
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section

/-- Same prefix transport at an ordinary-pivot center that need not itself be a finite history. -/
theorem transportPrefix6_boundary (s : Rank32.Shape) (u : Fin 25→ℝ) {P:Mat33}
    (hP:P∈Gr8) (hd:(pivotBlock8 (shapePiv8 s) P).det≠0)
    (hfix:∀ i:Fin 8,i.val < 6 → matVec33 P (normBasis25 s u i)=normBasis25 s u i)
    (j : Fin 6) :
    transportPrefix6 s u P j=normBasis25 s u j.castSucc.castSucc := by
  have h := pivotReadBasis8_reconstruct (shapePiv8 s) hP hd (hfix j.castSucc.castSucc j.isLt)
  rw [Fin.sum_univ_castSucc,Fin.sum_univ_castSucc] at h
  have hk6 : normBasis25 s u j.castSucc.castSucc (shapePiv8 s 6)=0 :=
    (normPolyBasis25_triangular s u _).1 _ ((wirePolyBasis35_triangular s 0).1 (by change j.val < 6; exact j.isLt))
  have hk7 : normBasis25 s u j.castSucc.castSucc (shapePiv8 s 7)=0 :=
    (normPolyBasis25_triangular s u _).1 _ ((wirePolyBasis35_triangular s 0).1 (by change j.val < 7; omega))
  change normBasis25 s u j.castSucc.castSucc =
    transportPrefix6 s u P j+
    normBasis25 s u j.castSucc.castSucc (shapePiv8 s 6) • pivotReadBasis8 (shapePiv8 s) P 6+
    normBasis25 s u j.castSucc.castSucc (shapePiv8 s 7) • pivotReadBasis8 (shapePiv8 s) P 7 at h
  rw [hk6,hk7,zero_smul,zero_smul,add_zero,add_zero] at h
  exact h.symm

theorem transportProd17_boundary (s : Rank32.Shape) (u : Fin 25→ℝ) {P:Mat33}
    (hP:P∈Gr8) (hd:(pivotBlock8 (shapePiv8 s) P).det≠0)
    (hfix:∀ i:Fin 8,i.val < 6 → matVec33 P (normBasis25 s u i)=normBasis25 s u i) :
    transportProd17 s u P=fun i=>polyToE32 (normProdBasis17 s u i) := by
  have he : transportPrefix6 s u P=transportPrefix6 s u (normProj25 s u) := by
    funext j
    rw [transportPrefix6_boundary s u hP hd hfix,transportPrefix6_center]
  unfold transportProd17
  rw [he,←transportProd17_center]
  rfl

theorem ordinary_boundary_prefix_recovery (s : Rank32.Shape) (u : Fin 25→ℝ) {P:Mat33}
    (hP:P∈Gr8) (hd:(pivotBlock8 (shapePiv8 s) P).det≠0)
    (hfix:∀ i:Fin 8,i.val < 6 → matVec33 P (normBasis25 s u i)=normBasis25 s u i)
    {r:ℕ} (hr:r≤6) :
    firstBasisSpan8 (normBasis25 s u) r=firstBasisSpan8 (pivotReadBasis8 (shapePiv8 s) P) r := by
  apply pivot_prefix_span_recovered _ hP hd
  · exact fun i hi=>hfix i (hi.trans_le hr)
  · exact fun i _=>(normPolyBasis25_triangular s u i).2
  · intro j i hj hji
    exact (normPolyBasis25_triangular s u j).1 _ ((wirePolyBasis35_triangular s 0).1 hji)

theorem boundary_lowFixed_mem_prefix (s : Rank32.Shape) (u : Fin 25→ℝ) {P:Mat33}
    (hP:P∈Gr8) (hd:(pivotBlock8 (shapePiv8 s) P).det≠0)
    (hfix:∀ i:Fin 8,i.val < 6 → matVec33 P (normBasis25 s u i)=normBasis25 s u i)
    {x : E32} (hx : matVec33 P x=x) (r d : ℕ) (hr : r≤6)
    (hcap : vecCap d x)
    (hcut : ∀ i:Fin 8,r ≤ i.val → d < wirePivotDeg s i) :
    x∈firstBasisSpan8 (normBasis25 s u) r := by
  rw [ordinary_boundary_prefix_recovery s u hP hd hfix hr,
    pivotReadBasis8_reconstruct _ hP hd hx]
  apply Submodule.sum_mem
  intro i _
  by_cases hi : i.val < r
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,hi,rfl⟩)
  · have hz : x (shapePiv8 s i)=0 := hcap _ (hcut i (by omega))
    rw [hz,zero_smul]; exact Submodule.zero_mem _

theorem actual_partner_limit_boundary (s t : Rank32.Shape) (u0 : Fin 25→ℝ) (ht:t≠.square16)
    {P0:Mat33} (hP0:P0∈Gr8) (hd:(pivotBlock8 (shapePiv8 s) P0).det≠0)
    (hfix0:∀ i:Fin 8,i.val < 6 → matVec33 P0 (normBasis25 s u0 i)=normBasis25 s u0 i)
    {α:Type*} {f:Filter α} [NeBot f] (u : α→Fin 25→ℝ) (a : α→ℝ) (x0:E32)
    (hP:Tendsto (fun i=>normProj25 t (u i)) f (𝓝 P0))
    (hx:Tendsto (fun i=>a i • polyToE32 (highPartner t (u i))) f (𝓝 x0)) :
    x0 0=0 ∧ x0∈firstBasisSpan8 (normBasis25 s u0) (if t=.product20 then 6 else 5) := by
  let x:=fun i=>a i • polyToE32 (highPartner t (u i))
  have hconst : ∀ i,x i 0=0 := by
    intro i; change a i*(highPartner t (u i)).coeff 0=0
    rw [highPartner_const_zero,mul_zero]
  have hconst' : x0 0=0 := by
    have h := (continuous_apply (0:Fin 33)).continuousAt.tendsto.comp hx
    exact tendsto_nhds_unique h ((tendsto_congr' (Eventually.of_forall hconst)).mpr tendsto_const_nhds)
  refine ⟨hconst',?_⟩
  have hfix : ∀ i,matVec33 (normProj25 t (u i)) (x i)=x i := by
    intro i
    change matVec33Lin (normProj25 t (u i)) (a i • polyToE32 (highPartner t (u i)))=x i
    rw [map_smul]; exact congrArg (fun v=>a i • v) (highPartner_fixes t (u i))
  have hfixx := projector_fixed_limit hP hx (Eventually.of_forall hfix)
  let d:=32-wirePivotDeg t 6
  have hcap : vecCap d x0 := (vecCap_closed d).mem_of_tendsto hx (Eventually.of_forall fun i=>
    vecCap_smul (a i) (vecCap_polyToE32 (highPartner_monic_cap t (u i) ht).1))
  cases t
  · exact (ht rfl).elim
  · change x0∈firstBasisSpan8 (normBasis25 s u0) 6
    apply boundary_lowFixed_mem_prefix s u0 hP0 hd hfix0 hfixx 6 12 (by decide) hcap
    intro i hi
    cases s <;> fin_cases i <;> simp_all [wirePivotDeg]
  · change x0∈firstBasisSpan8 (normBasis25 s u0) 5
    apply boundary_lowFixed_mem_prefix s u0 hP0 hd hfix0 hfixx 5 8 (by decide) hcap
    intro i hi
    cases s <;> fin_cases i <;> simp_all [wirePivotDeg]

theorem actual_rank17_moving_annihilator_boundary (s t : Rank32.Shape) (u0:Fin 25→ℝ)
    {P0:Mat33} (hP0:P0∈Gr8) (hd0:(pivotBlock8 (shapePiv8 s) P0).det≠0)
    (hfix0:∀ i:Fin 8,i.val < 6 → matVec33 P0 (normBasis25 s u0 i)=normBasis25 s u0 i)
    (hcenter:LinearIndependent ℝ (fun i=>polyToE32 (normProdBasis17 s u0 i)))
    {α:Type*} {f:Filter α} {u:α→Fin 25→ℝ}
    (hP:Tendsto (fun i=>normProj25 t (u i)) f (𝓝 P0)) :
    ∃ G : α→Fin 17→E32,∃ G0 : Fin 17→E32,
      (∀ k:Fin 33,Tendsto (fun i=>gramAnn (G i) (ebasis k)) f (𝓝 (gramAnn G0 (ebasis k)))) ∧
      (∀ᶠ i in f,∀ x,gramAnn (G i) x=0 ↔ x∈normVecProd6 t (u i)) ∧
      ∀ x,gramAnn G0 x=0 ↔ x∈normVecProd6 s u0 := by
  let G0 := transportProd17 s u0 P0
  let G := fun i=>transportProd17 s u0 (normProj25 t (u i))
  have h0 : LinearIndependent ℝ G0 := by
    dsimp only [G0]; rw [transportProd17_boundary s u0 hP0 hd0 hfix0]; exact hcenter
  have hG : Tendsto G f (𝓝 G0) :=
    (productFrame17_continuous.continuousAt.comp (transportPrefix6_continuousAt s u0 hd0)).tendsto.comp hP
  have hdet : Tendsto (fun i=>(coeffGram (G i)).det) f (𝓝 (coeffGram G0).det) :=
    continuous_coeffGram.matrix_det.continuousAt.tendsto.comp hG
  have hGi : ∀ᶠ i in f,LinearIndependent ℝ (G i) :=
    (hdet.eventually_ne (coeffGram_det_ne h0)).mono fun i h=> (coeffGram_det_ne_iff _).mp h
  have hPivot := pivotBlock_eventually_nonzero (shapePiv8 s) hP hd0
  have hspan (t : Rank32.Shape) (v : Fin 25→ℝ)
      (h : LinearIndependent ℝ (transportProd17 s u0 (normProj25 t v)))
      (hd : (pivotBlock8 (shapePiv8 s) (normProj25 t v)).det≠0) :
      Submodule.span ℝ (Set.range (transportProd17 s u0 (normProj25 t v)))=normVecProd6 t v := by
    have hle : Submodule.span ℝ (Set.range (transportProd17 s u0 (normProj25 t v)))≤normVecProd6 t v :=
      Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact transportProd17_mem s t u0 v hd i)
    have hl : Module.finrank ℝ (Submodule.span ℝ (Set.range (transportProd17 s u0 (normProj25 t v))))=17 := by
      rw [finrank_span_eq_card h,Fintype.card_fin]
    exact Submodule.eq_of_le_of_finrank_le hle ((normVecProd6_rank_le t v).trans hl.symm.le)
  have heq : G0=transportProd17 s u0 (normProj25 s u0) := by
    dsimp only [G0]; rw [transportProd17_boundary s u0 hP0 hd0 hfix0,transportProd17_center s u0]
  obtain ⟨hann,hker,hker0⟩ := moving_gram_annihilator h0 hG hGi
  refine ⟨G,G0,hann,?_,?_⟩
  · filter_upwards [hker,hGi,hPivot] with i hk hi hd
    rw [←hspan t (u i) hi hd]; exact hk
  · have h0' : LinearIndependent ℝ (transportProd17 s u0 (normProj25 s u0)) := heq ▸ h0
    rw [←hspan s u0 h0' (actual_norm_pivot_det s u0),←heq]; exact hker0

#print axioms actual_partner_limit_boundary
#print axioms actual_rank17_moving_annihilator_boundary
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart6

-- Source DropUnion.BoundaryRank17Exclusion
section PhysicalPart7
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section
/-- Actual higher-to-lower exclusion at an ordinary-pivot boundary center where the rank-17 product
guard and corresponding original multiplication injection hold. No sequential relation,
moving-chart, bounded output, or partner-limit assumptions remain. -/
theorem actual_rank17_no_higher_approach_boundary (s t : Rank32.Shape) (u0 : Fin 25→ℝ)
    {P0:Mat33} (hP0:P0∈Gr8) (hd0:(pivotBlock8 (shapePiv8 s) P0).det≠0)
    (hfix0:∀ i:Fin 8,i.val < 6 → matVec33 P0 (normBasis25 s u0 i)=normBasis25 s u0 i)
    (hMcap:vecCap (wirePivotDeg s 6) (pivotReadBasis8 (shapePiv8 s) P0 6))
    (ht:t≠.square16) (hhigh:wirePivotDeg s 6 < wirePivotDeg t 6)
    (hrank:LinearIndependent ℝ (fun i=>polyToE32 (normProdBasis17 s u0 i)))
    (hinj : ∀ x:E32,x∈firstBasisSpan8 (normBasis25 s u0) (if t=.product20 then 6 else 5) →
      x 0=0 → vecProd32 (pivotReadBasis8 (shapePiv8 s) P0 6) x∈normVecProd6 s u0 →
      x=0)
    (u : ℕ→Fin 25→ℝ) (hP:Tendsto (fun i=>normProj25 t (u i)) atTop (𝓝 P0)) : False := by
  let d := shapePiv8 s
  let B0 := pivotReadBasis8 d P0
  let B := fun i=>pivotReadBasis8 d (normProj25 t (u i))
  have hPivot := pivotBlock_eventually_nonzero d hP hd0
  have hB : Tendsto B atTop (𝓝 B0) :=
    (pivotReadBasis8_continuousAt d hd0).tendsto.comp hP
  obtain ⟨G,G0,hann,hker,hker0⟩ := actual_rank17_moving_annihilator_boundary s t u0 hP0 hd0 hfix0 hrank hP
  have hBoth := hPivot.and hker
  obtain ⟨N,hN⟩ := eventually_atTop.mp hBoth
  let v := fun n=>u (n+N)
  let M := fun n=>B (n+N) 6
  let Y := fun n=>B (n+N) 7
  let L := fun n=>polyToE32 (highPartner t (v n))
  let ann := fun n=>gramAnn (G (n+N))
  let mulOp := fun n=>vecProd32Lin (M n)
  let W := {x:E32 | x∈firstBasisSpan8 (normBasis25 s u0) (if t=.product20 then 6 else 5) ∧ x 0=0}
  let c := fun n=>M n (shapePiv8 t 6)
  have hshift : Tendsto (fun n:ℕ=>n+N) atTop atTop := tendsto_add_atTop_nat N
  have hMv : Tendsto M atTop (𝓝 (B0 6)) := (continuous_apply (6:Fin 8)).continuousAt.tendsto.comp (hB.comp hshift)
  have hYv : Tendsto Y atTop (𝓝 (B0 7)) := (continuous_apply (7:Fin 8)).continuousAt.tendsto.comp (hB.comp hshift)
  have hM0 : B0 6 (shapePiv8 t 6)=0 := hMcap _ hhigh
  have hc : Tendsto c atTop (𝓝 0) := by
    have hh := (continuous_apply (shapePiv8 t 6)).continuousAt.tendsto.comp hMv
    rw [hM0] at hh; exact hh
  have hyBound : ∃ C:ℝ,∀ n k,|Y n k|≤C := by
    have hb := Metric.isBounded_range_of_tendsto Y hYv
    obtain ⟨C,hC⟩ := (Metric.isBounded_iff_subset_closedBall (0:E32)).mp hb
    refine ⟨C,fun n k=>?_⟩
    have h := hC (Set.mem_range_self n)
    rw [Metric.mem_closedBall,dist_zero_right] at h
    exact (Real.norm_eq_abs _ ▸ norm_le_pi_norm (Y n) k).trans h
  obtain ⟨CY,hCY⟩ := hyBound
  have hLnorm : ∀ n,1≤normSq33 (L n) := fun n=>highPartner_norm_lower t (v n) ht
  have hann' : ∀ k:Fin 33,Tendsto (fun n=>ann n (ebasis k)) atTop (𝓝 (gramAnn G0 (ebasis k))) :=
    fun k=>(hann k).comp hshift
  have hmul : ∀ k:Fin 33,Tendsto (fun n=>mulOp n (ebasis k)) atTop (𝓝 (vecProd32Lin (B0 6) (ebasis k))) := by
    intro k
    have hh : Continuous (fun x:E32=>vecProd32 x (ebasis k)) := by
      have hp : Continuous (fun x:E32=>(x,ebasis k)) := continuous_id.prodMk continuous_const
      change Continuous ((fun z:E32×E32=>vecProd32 z.1 z.2) ∘ (fun x:E32=>(x,ebasis k)))
      exact continuous_vecProd32.comp hp
    exact hh.continuousAt.tendsto.comp hMv
  have hrel : ∀ n,ann n (c n • Y n-mulOp n (L n))=0 := by
    intro n
    obtain ⟨hdet,hann'⟩ := hN (n+N) (by omega)
    obtain ⟨m,y,hm,hy,hmcap,hycap,hcne,hy32,hrel'⟩ :=
      actual_pivot_collapse_witness s t (v n) ht hdet
    change polyToE32 m=M n at hm
    change polyToE32 y=Y n at hy
    have hc' : c n=m.coeff (wirePivotDeg t 6) := by
      change M n (shapePiv8 t 6)=m.coeff (wirePivotDeg t 6)
      rw [←hm]
      rfl
    have hmap : polyToE32 (C (m.coeff (wirePivotDeg t 6))*y-m*highPartner t (v n))∈normVecProd6 t (v n) :=
      ⟨_,hrel',rfl⟩
    rw [map_sub,←poly_smul,map_smul,hy] at hmap
    rw [←vecProd32_poly m (highPartner t (v n))
      (hasCap_mono ((wirePolyBasis35_triangular t 0).2.1 6) hmcap)
      (hasCap_mono (Nat.sub_le _ _) (highPartner_monic_cap t (v n) ht).1),hm,←hc'] at hmap
    exact (hann' _).mpr hmap
  have hLlim : ∀ (φ : ℕ→ℕ) (z:E32),StrictMono φ →
      Tendsto (fun n=>(norm33 (L (φ n)))⁻¹ • L (φ n)) atTop (𝓝 z) → z∈W := by
    intro φ z hφ hz
    have hh : Tendsto (fun n=>normProj25 t (v (φ n))) atTop (𝓝 P0) :=
      (hP.comp hshift).comp hφ.tendsto_atTop
    obtain ⟨hc0,hpref⟩ := actual_partner_limit_boundary s t u0 ht hP0 hd0 hfix0 (fun n=>v (φ n)) (fun n=>(norm33 (L (φ n)))⁻¹) z hh hz
    exact ⟨hpref,hc0⟩
  have h_inj : ∀ x∈W,gramAnn G0 (vecProd32Lin (B0 6) x)=0 → x=0 := by
    rintro x ⟨hx,hx0⟩ h
    exact hinj x hx hx0 ((hker0 _).mp h)
  exact pivot_collapse_exclusion hc hCY hLnorm hLlim hann' hmul hrel h_inj


#print axioms actual_rank17_no_higher_approach_boundary
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart7

-- Source DropUnion.ANormSurjectivity
section PhysicalPart8
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section

/-- Explicit legal real raw A gate weights (slot1 zero), for all 25 original normalized parameters. -/
def aRawOfNorm (u : Fin 25→ℝ) : Fin 27→ℝ :=
  let q3 := (u 1-1)/2
  let q5 := q3+1
  let γB := q3*q5
  let p2 := u 3+u 0*γB-q3*u 2
  let p4 := u 2-p2
  let γa := p2*p4
  ![u 0,0,p2,q3,p4,q5,u 4,u 5,u 6,u 7-γa,u 8-γB,
    u 9,u 10,u 11,u 12-u 14*γa,u 13-u 14*γB,u 14,
    u 15,u 16-u 18*γa,u 17-u 18*γB,u 18,u 19,
    u 20,u 21-u 23*γa,u 22-u 23*γB,u 23,u 24]

theorem aRawOfNorm_reparam (u:Fin 25→ℝ) :
    reparam35To25 .square16 (padGate27 (aRawOfNorm u))=u := by
  funext i
  fin_cases i <;> simp [reparam35To25,padGate27,aRawOfNorm] <;> ring

theorem aNormProj_actual (u:Fin 25→ℝ) : normProj25 .square16 u∈ActualSpacesA := by
  apply (mem_ActualSpaces_iff_wireBasis8 .square16 _).mpr
  refine ⟨(normProj25_frame_fixes .square16 u).1,aRawOfNorm u,?_⟩
  intro i
  rw [←mem_subspaceOfProj_iff,←normProj25_span_basis]
  have hs := congrArg (Submodule.map polyToE32)
    (span_wirePolyBasis35_eq_normPolyBasis25 .square16 (padGate27 (aRawOfNorm u)))
  rw [Submodule.map_span,Submodule.map_span,←Set.range_comp,←Set.range_comp,aRawOfNorm_reparam] at hs
  change Submodule.span ℝ (Set.range (wireBasis8 .square16 (aRawOfNorm u)))=
    Submodule.span ℝ (Set.range (normBasis25 .square16 u)) at hs
  rw [←hs]
  exact Submodule.subset_span ⟨i,rfl⟩

theorem aActualSpaces_eq_normProj_range : ActualSpacesA=Set.range (normProj25 .square16) :=
  Set.Subset.antisymm (actualSpaces_subset_range_normProj25 .square16)
    (by rintro _ ⟨u,rfl⟩; exact aNormProj_actual u)

#print axioms aNormProj_actual
#print axioms aActualSpaces_eq_normProj_range
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart8
