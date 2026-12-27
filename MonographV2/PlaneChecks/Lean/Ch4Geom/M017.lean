module
public import Ch4Geom.M015
public import Ch4Geom.M016
public import Ch4Geom.M003
public import DropUnion.AZeroSeam

-- Source BGeneralSeamSixthU
section PhysicalPart1
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Polynomial Set
noncomputable section
set_option maxHeartbeats 700000

/-- The actual seam last-factor kernel, with the original constant-free
five-coordinate U space. No extra premise on the final W is required. -/
theorem genSeamU_kernel_at_zero (p : PrefixParams) (hD : p.D0_drop≠0)
    (ρ s x : ℝ) (v : Fin 3→ℝ) (hv : v≠0) (d : Fin 5→ℝ) (w : Fin 4→ℝ)
    (c : ℝ) (q : ℝ[X]) (hq : q∈V_sub p)
    (he : genSeamU p d*(T_drop p+genSeamW p w)=C c*genSeamM p ρ s x 0 v+q) :
    genSeamU p d=0 := by
  let M := genSeamM p ρ s x 0 v
  let W := genSeamW p w
  let U := genSeamU p d
  let l := genSeamLcoords p 0 v
  have hM := genSeamM_cap p ρ s x 0 v
  have hqcap := (mem_V_sub_props p hq).1
  have hTWcap : HasCap 12 (T_drop p+W) := hasCap_add (hasCap_T p) (hasCap_mono (by decide) (genSeamW_cap p w))
  have hTW12 : (T_drop p+W).coeff 12=1 := by rw [coeff_add,coeff_T_12,genSeamW_cap p w 12 (by decide),add_zero]
  have hU12 : U.coeff 12=d 4 := by
    unfold U genSeamU
    rw [coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,coeff_T_12,hasCap_H p 12 (by decide),hasCap_eplus _ _ _ 12 (by decide)]
    ring
  have hd4 : d 4=0 := by
    have h := congrArg (fun P : ℝ[X]=>P.coeff 24) he
    change (U*(T_drop p+W)).coeff 24=(C c*M+q).coeff 24 at h
    rw [show (U*(T_drop p+W)).coeff 24=U.coeff 12*(T_drop p+W).coeff 12 from coeff_top_mul (genSeamU_cap p d) hTWcap,
      hU12,hTW12,coeff_add,coeff_C_mul,hM.1 24 (by decide),hqcap 24 (by decide)] at h
    simpa using h
  have hUeq : U=C (d 3)*H_drop p+eplusPoly (d 2) (d 1) (d 0) := by unfold U genSeamU; rw [hd4]; simp
  have hUcap : HasCap 8 U := by rw [hUeq]; exact hasCap_add (hasCap_C_mul _ (hasCap_H p)) (hasCap_mono (by decide) (hasCap_eplus _ _ _))
  have hU8 : U.coeff 8=d 3 := by rw [hUeq,coeff_add,coeff_C_mul,coeff_H_8,hasCap_eplus _ _ _ 8 (by decide),mul_one,add_zero]
  have hd3 : d 3=c := by
    have h := congrArg (fun P : ℝ[X]=>P.coeff 20) he
    change (U*(T_drop p+W)).coeff 20=(C c*M+q).coeff 20 at h
    rw [show (U*(T_drop p+W)).coeff 20=U.coeff 8*(T_drop p+W).coeff 12 from coeff_top_mul hUcap hTWcap,
      hU8,hTW12,coeff_add,coeff_C_mul,hM.2,hqcap 20 (by decide)] at h
    simpa using h
  by_cases hc : c=0
  · have hE : U=eplusPoly (d 2) (d 1) (d 0) := by rw [hUeq,hd3,hc]; simp
    have hprod : T_drop p*eplusPoly (d 2) (d 1) (d 0)=q-eplusPoly (d 2) (d 1) (d 0)*W := by
      change U*(T_drop p+W)=C c*M+q at he
      rw [hE,hc,C_0,zero_mul,zero_add] at he
      linear_combination he
    have hcap : HasCap 12 (q-eplusPoly (d 2) (d 1) (d 0)*W) :=
      hasCap_sub hqcap (hasCap_mul (hasCap_eplus _ _ _) (genSeamW_cap p w))
    obtain ⟨h16,h14,h13⟩ := T_eplus_high p (d 2) (d 1) (d 0)
    rw [hprod,hcap 16 (by decide)] at h16
    rw [hprod,hcap 14 (by decide),←h16,mul_zero,zero_add] at h14
    rw [hprod,hcap 13 (by decide),←h16,mul_zero,zero_add] at h13
    change U=0
    rw [hE,←h16,←h14,←h13]
    simp [eplusPoly]
  · let l' : Fin 3→ℝ := ![d 2/c,d 1/c,d 0/c]
    let P := M_B_seam_poly p (w 3) (eplusPoly (w 2) (w 1) (w 0))
      (eplusPoly (l' 0) (l' 1) (l' 2)) (polyOf3 0)
    let q' := C c⁻¹*q
    have hq' : q'∈V_sub p := by unfold q'; rw [←smul_eq_C_mul]; exact Submodule.smul_mem _ _ hq
    have hP : P=M+q' := by
      have hscale := congrArg (fun r : ℝ[X]=>C c⁻¹*r) he
      change C c⁻¹*(U*(T_drop p+W))=C c⁻¹*(C c*M+q) at hscale
      rw [hUeq,hd3] at hscale
      have hc1 : C c⁻¹*C c=(1:ℝ[X]) := by rw [←map_mul,inv_mul_cancel₀ hc,map_one]
      have hprod : C c⁻¹*(C c*H_drop p+eplusPoly (d 2) (d 1) (d 0))=H_drop p+eplusPoly (l' 0) (l' 1) (l' 2) := by
        rw [mul_add,←mul_assoc,hc1,one_mul]
        unfold eplusPoly l'
        simp [div_eq_mul_inv,map_mul]
        ring
      rw [←mul_assoc,hprod] at hscale
      have hr : C c⁻¹*(C c*M+q)=M+q' := by rw [mul_add,←mul_assoc,hc1,one_mul]
      rw [hr] at hscale
      unfold P M_B_seam_poly
      have hz : polyOf3 (0 : Fin 3→ℝ)=0 := by simp [polyOf3]
      rw [hz,add_zero]
      calc _ = (H_drop p+eplusPoly (l' 0) (l' 1) (l' 2))*(T_drop p+(C (w 3)*H_drop p+eplusPoly (w 2) (w 1) (w 0))) := by ring
           _ = _ := hscale
    obtain ⟨hLP,hρ⟩ := genSeamHigh_readout p hD ρ s x 0 v q' hq'
    change genSeamHighLprime p (M+q')=l+ρ • ![1,p.h-p.delta,p.B-p.eps] at hLP
    change genSeamRhoRead p (M+q')=ρ at hρ
    obtain ⟨hLP',hρ'⟩ := genSeamHigh_general p hD (w 3) (w 2) (w 1) (w 0) l' 0 0 (Submodule.zero_mem _)
    change genSeamHighLprime p (P+0)=l'+(w 3) • ![1,p.h-p.delta,p.B-p.eps] at hLP'
    change genSeamRhoRead p (P+0)=w 3 at hρ'
    rw [add_zero,hP,hρ] at hρ'
    rw [add_zero,hP,hLP,←hρ'] at hLP'
    have hl : l=l' := add_right_cancel hLP'
    have hrem : (H_drop p+genSeamL p 0 v)*(W-(C ρ*H_drop p+eplusPoly 0 s x))-polyOf3 v=q' := by
      unfold P M genSeamM M_B_seam_poly at hP
      have hz : polyOf3 (0 : Fin 3→ℝ)=0 := by simp [polyOf3]
      rw [hz,add_zero,←hl] at hP
      have hW : T_drop p+C (w 3)*H_drop p+eplusPoly (w 2) (w 1) (w 0)=T_drop p+W := by unfold W genSeamW; ring
      rw [hW] at hP
      change (T_drop p+W)*(H_drop p+genSeamL p 0 v)=(T_drop p+C ρ*H_drop p+eplusPoly 0 s x)*(H_drop p+genSeamL p 0 v)+polyOf3 v+q' at hP
      linear_combination hP
    have hK : K_drop p (genSeamL p 0 v)=0 := by rw [genSeamK p hD,zero_smul]
    have hm : W-(C ρ*H_drop p+eplusPoly 0 s x)∈V8Plus_sub p := Submodule.sub_mem _ (genSeamW_mem p w) ((mem_V8Plus_iff p _).mpr ⟨ρ,0,s,x,rfl⟩)
    apply False.elim
    apply seam_u_kernel_impossible p hK hm hv
    change (H_drop p+genSeamL p 0 v)*(W-(C ρ*H_drop p+eplusPoly 0 s x))-polyOf3 v∈V_sub p
    rw [hrem]
    exact hq'

#print axioms genSeamU_kernel_at_zero
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart1

-- Source DropUnion.BGeneralSeamCanonicalSixth
section PhysicalPart2
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section
set_option maxHeartbeats 1000000

/-- Exact canonical sixth row of the actual general seam, differing from the
original corrected last product only by its fifth generator and old readout span. -/
theorem genSeam_original_sixth (p:PrefixParams) (ρ s x τ:ℝ) (v:Fin 3→ℝ) (u:Fin 5→ℝ) (w:Fin 4→ℝ) :
    ∃ c:ℝ,∃ q∈V_sub p,pivotReadBasis8 (shapePiv8 .product20) (genSeamProj p ρ s x τ v u w) 7=
      polyToE32 (genSeamZ p ρ s x τ v u w+C c*genSeamM p ρ s x τ v+q) := by
  let G := genSeamBasis p ρ s x τ v u w
  let P := genSeamProj p ρ s x τ v u w
  let d := shapePiv8 .product20
  let B := pivotReadBasis8 d P
  have hP := (genSeamProj_fixes p ρ s x τ v u w).1
  have hf := (genSeamProj_fixes p ρ s x τ v u w).2
  have hd := genSeamProj_pivotDet p ρ s x τ v u w
  have hrec := pivotReadBasis8_reconstruct d hP hd (hf 7)
  rw [Fin.sum_univ_castSucc,Fin.sum_univ_castSucc] at hrec
  let S := ∑ i:Fin 6,G 7 (d i.castSucc.castSucc) • B i.castSucc.castSucc
  let c := G 7 (d 6)
  change G 7=S+c • B 6+G 7 (d 7) • B 7 at hrec
  have h7 : G 7 (d 7)=1 := (genSeamBasis_triangular p ρ s x τ v u w 7).2
  rw [h7,one_smul] at hrec
  have he : B 7=G 7-S-c • B 6 := by rw [hrec]; abel
  have hS : S∈firstBasisSpan8 B 6 := Submodule.sum_mem _ fun i _=>Submodule.smul_mem _ _ (Submodule.subset_span ⟨i.castSucc.castSucc,i.isLt,rfl⟩)
  have hspan : firstBasisSpan8 G 6=firstBasisSpan8 B 6 := by
    apply pivot_prefix_span_recovered d hP hd
    · exact fun j _=>hf j
    · exact fun j _=>(genSeamBasis_triangular p ρ s x τ v u w j).2
    · exact fun j i _ hji=>(genSeamBasis_triangular p ρ s x τ v u w j).1 _ ((wirePolyBasis35_triangular .product20 0).1 hji)
  rw [←hspan,genSeam_prefixSpan p ρ s x τ v u w] at hS
  obtain ⟨r,hr,heq⟩ := hS
  obtain ⟨q,hq,hM⟩ := genSeam_original_fifth p ρ s x τ v u w
  change B 6=polyToE32 (genSeamM p ρ s x τ v+q) at hM
  refine ⟨-c,-r-c • q,Submodule.sub_mem _ (Submodule.neg_mem _ hr) (Submodule.smul_mem _ _ hq),?_⟩
  change B 7=polyToE32 (genSeamZ p ρ s x τ v u w+C (-c)*genSeamM p ρ s x τ v+(-r-c • q))
  rw [he,←heq,hM,←map_smul]
  change polyToE32 (genSeamZ p ρ s x τ v u w)-polyToE32 r-polyToE32 (c • (genSeamM p ρ s x τ v+q))=_
  rw [←map_sub,←map_sub]
  congr 1
  simp only [smul_eq_C_mul,map_neg]
  ring

#print axioms genSeam_original_sixth
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart2

-- Source BGeneralSeamSixthUnique
section PhysicalPart3
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Polynomial Set
noncomputable section
set_option maxHeartbeats 500000

theorem genSeamU_zero (p : PrefixParams) (d : Fin 5→ℝ) (h : genSeamU p d=0) : d=0 := by
  have h4 := congrArg (fun P : ℝ[X]=>P.coeff 12) h
  norm_num [genSeamU,T_drop,H_drop,eplusPoly,Q_poly,S_poly,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X] at h4
  have h3 := congrArg (fun P : ℝ[X]=>P.coeff 8) h
  norm_num [genSeamU,T_drop,H_drop,eplusPoly,Q_poly,S_poly,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,h4] at h3
  have h2 := congrArg (fun P : ℝ[X]=>P.coeff 4) h
  norm_num [genSeamU,T_drop,H_drop,eplusPoly,Q_poly,S_poly,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,h4,h3] at h2
  have h1 := congrArg (fun P : ℝ[X]=>P.coeff 2) h
  norm_num [genSeamU,T_drop,H_drop,eplusPoly,Q_poly,S_poly,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,h4,h3,h2] at h1
  have h0 := congrArg (fun P : ℝ[X]=>P.coeff 1) h
  norm_num [genSeamU,T_drop,H_drop,eplusPoly,Q_poly,S_poly,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,h4,h3,h2,h1] at h0
  ext i; fin_cases i <;> assumption

theorem genSeamU_sub (p : PrefixParams) (u u' : Fin 5→ℝ) :
    genSeamU p (u-u')=genSeamU p u-genSeamU p u' := by
  unfold genSeamU eplusPoly
  simp only [Pi.sub_apply,map_sub]
  ring

theorem genSeamW_injective (p : PrefixParams) : Function.Injective (genSeamW p) := by
  intro w w' he
  let d : Fin 5→ℝ := ![w 0-w' 0,w 1-w' 1,w 2-w' 2,w 3-w' 3,0]
  have hd : genSeamU p d=0 := by
    have h : genSeamU p d=genSeamW p w-genSeamW p w' := by
      simp [d,genSeamU,genSeamW,eplusPoly,map_sub]
      ring
    rw [h,he,sub_self]
  have hz := genSeamU_zero p d hd
  have h0 : w 0-w' 0=0 := congrFun hz 0
  have h1 : w 1-w' 1=0 := congrFun hz 1
  have h2 : w 2-w' 2=0 := congrFun hz 2
  have h3 : w 3-w' 3=0 := congrFun hz 3
  ext i; fin_cases i <;> apply sub_eq_zero.mp <;> assumption

/-- At an original guarded seam point, the actual last canonical column
uniquely determines all remaining 9 parameters, not merely the fifth. -/
theorem genSeamSixth_unique (p : PrefixParams) (hD : p.D0_drop≠0)
    (ρ s x : ℝ) (v : Fin 3→ℝ) (hv : v≠0) (hguard : polyOf3 v*L0_drop p∉V2_sub p)
    (u u' : Fin 5→ℝ) (w w' : Fin 4→ℝ)
    (h : pivotReadBasis8 (shapePiv8 .product20) (genSeamProj p ρ s x 0 v u w) 7=
      pivotReadBasis8 (shapePiv8 .product20) (genSeamProj p ρ s x 0 v u' w') 7) :
    u=u' ∧ w=w' := by
  obtain ⟨c,q,hq,h1⟩ := genSeam_original_sixth p ρ s x 0 v u w
  obtain ⟨c',q',hq',h2⟩ := genSeam_original_sixth p ρ s x 0 v u' w'
  rw [h1,h2] at h
  let M := genSeamM p ρ s x 0 v
  let Z := genSeamZ p ρ s x 0 v u w
  let Z' := genSeamZ p ρ s x 0 v u' w'
  have hcap (α : Fin 5→ℝ) (β : Fin 4→ℝ) (z : ℝ) (r : ℝ[X]) (hr : r∈V_sub p) :
      HasCap 32 (genSeamZ p ρ s x 0 v α β+C z*M+r) :=
    hasCap_add (hasCap_add (genSeamZ_cap p ρ s x 0 v α β).1
      (hasCap_mono (by decide) (hasCap_C_mul _ (genSeamM_cap p ρ s x 0 v).1)))
      (hasCap_mono (by decide) (mem_V_sub_props p hr).1)
  have hh := polyToE32_inj_cap32 (hcap u w c q hq) (hcap u' w' c' q' hq') h
  have he : Z=Z'+C (c'-c)*M+(q'-q) := by
    change Z+C c*M+q=Z'+C c'*M+q' at hh
    rw [map_sub]
    linear_combination hh
  have hW := genSeamW_unique_at_zero p hD ρ s x v hguard u u' w w' (c'-c) (q'-q) (Submodule.sub_mem _ hq' hq) he
  have hw := genSeamW_injective p hW
  subst w'
  have heU : genSeamU p (u-u')*(T_drop p+genSeamW p w)=C (c'-c)*M+(q'-q) := by
    change (M+genSeamU p u)*(T_drop p+genSeamW p w)=(M+genSeamU p u')*(T_drop p+genSeamW p w)+C (c'-c)*M+(q'-q) at he
    rw [genSeamU_sub]
    linear_combination he
  have hu := genSeamU_zero p (u-u') (genSeamU_kernel_at_zero p hD ρ s x v hv (u-u') w (c'-c) (q'-q) (Submodule.sub_mem _ hq' hq) heU)
  exact ⟨sub_eq_zero.mp hu,rfl⟩

#print axioms genSeamSixth_unique
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart3

-- Source DropUnion.MovingEdgeLimit
section PhysicalPart4
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
open scoped Matrix
noncomputable section

def edgeCompVec {r:ℕ} (B:Fin r→E32) (x:Fin r→ℝ) : E32 :=
  ∑ i:Fin r,x i • B i

def movingEdgeColumns {s r:ℕ} (G:Fin s→E32) (B:Fin r→E32) (D:E32) : Fin r→E32 :=
  fun i=>gramAnn G (vecProd32 D (B i))

def edgeLeftInverse {r:ℕ} (F:Fin r→E32) : Matrix (Fin r) (Fin 33) ℝ :=
  (coeffGram F)⁻¹*(coeffColumns F)ᵀ

lemma edgeLeftInverse_exact {r:ℕ} {F:Fin r→E32} (hF:LinearIndependent ℝ F) (x:Fin r→ℝ) :
    edgeLeftInverse F *ᵥ (edgeCompVec F x)=x := by
  unfold edgeCompVec edgeLeftInverse
  rw [←coeffColumns_mulVec,Matrix.mulVec_mulVec,Matrix.mul_assoc]
  change ((coeffGram F)⁻¹*coeffGram F)*ᵥ x=_
  rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (coeffGram_det_ne hF)),Matrix.one_mulVec]

lemma edgeLeftInverse_continuousAt {r:ℕ} {F:Fin r→E32} (hF:LinearIndependent ℝ F) :
    ContinuousAt edgeLeftInverse F := by
  have hI : ContinuousAt (fun H : Fin r→E32=>(coeffGram H)⁻¹) F := by
    apply ContinuousAt.comp (continuousAt_matrix_inv _ ?_) continuous_coeffGram.continuousAt
    rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ (coeffGram_det_ne hF)
  have hm : Continuous (fun z : Matrix (Fin r) (Fin r) ℝ × Matrix (Fin r) (Fin 33) ℝ=>z.1*z.2) := continuous_fst.matrix_mul continuous_snd
  exact hm.continuousAt.comp (hI.prodMk continuous_coeffColumns.matrix_transpose.continuousAt)

lemma movingEdgeColumns_tendsto {r s:ℕ} {α:Type*} {f:Filter α}
    {G:α→Fin s→E32} {G0:Fin s→E32} (hG:LinearIndependent ℝ G0)
    (hGT:Tendsto G f (𝓝 G0)) {B:α→Fin r→E32} {B0:Fin r→E32}
    (hB:Tendsto B f (𝓝 B0)) {D:α→E32} {D0:E32} (hD:Tendsto D f (𝓝 D0)) :
    Tendsto (fun t=>movingEdgeColumns (G t) (B t) (D t)) f
      (𝓝 (movingEdgeColumns G0 B0 D0)) := by
  rw [tendsto_pi_nhds]
  intro i
  have hmat := (gramAnnMatrix_continuousAt hG).tendsto.comp hGT
  have hBi := (continuous_apply i).continuousAt.tendsto.comp hB
  have hprod := continuous_vecProd32.continuousAt.tendsto.comp (hD.prodMk_nhds hBi)
  have hmv : Continuous (fun z:Mat33×E32=>matVec33 z.1 z.2) := by
    open StructureCompetition.SemiGeometry StructureCompetition.RealProjection in
    exact pmap_continuous pmap_matVec33
  exact hmv.continuousAt.tendsto.comp (hmat.prodMk_nhds hprod)

lemma vecProd32_sum_right {r:ℕ} (D:E32) (B:Fin r→E32) (x:Fin r→ℝ) :
    vecProd32 D (edgeCompVec B x) = edgeCompVec (fun i=>vecProd32 D (B i)) x := by
  unfold edgeCompVec
  rw [show vecProd32 D (∑ i:Fin r,x i • B i) = ∑ i:Fin r,vecProd32 D (x i • B i) by
    classical
    induction (Finset.univ : Finset (Fin r)) using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => simp [Finset.sum_insert,hi,ih]]
  simp

lemma vecProd32_comm (x y:E32) : vecProd32 x y=vecProd32 y x := by
  unfold vecProd32
  rw [mul_comm]

/-- Exact finite-dimensional moving-base square-escape identity. Instead of bounding
a quadratic remainder by another estimate, absorb it into the multiplication
columns at 2D+R/c. Their limiting left inverse is controlled by the original
complementary multiplication injection. Hence c*r converges, not just bounded. -/
theorem moving_edge_scaled_coordinates_limit {r s:ℕ} {α:Type*} {f:Filter α}
    {G:α→Fin s→E32} {G0:Fin s→E32} (hG:LinearIndependent ℝ G0)
    (hGT:Tendsto G f (𝓝 G0)) {B:α→Fin r→E32} {B0:Fin r→E32}
    (hBT:Tendsto B f (𝓝 B0)) {D:α→E32} {D0:E32} (hDT:Tendsto D f (𝓝 D0))
    (hInj:LinearIndependent ℝ (movingEdgeColumns G0 B0 ((2:ℝ) • D0)))
    {c:α→ℝ} {x:α→Fin r→ℝ}
    (hc:∀ᶠ t in f,c t≠0)
    (hsmall:Tendsto (fun t=>(c t)⁻¹ • edgeCompVec (B t) (x t)) f (𝓝 0))
    (hD2:∀ᶠ t in f,gramAnn (G t) (vecProd32 (D t) (D t))=0)
    {Y0:E32}
    (hY:Tendsto (fun t=>gramAnn (G t)
      (vecProd32 (c t • D t+edgeCompVec (B t) (x t))
        (c t • D t+edgeCompVec (B t) (x t)))) f (𝓝 Y0)) :
    Tendsto (fun t=>c t • x t) f
      (𝓝 (edgeLeftInverse (movingEdgeColumns G0 B0 ((2:ℝ) • D0))*ᵥ Y0)) := by
  let F0 := movingEdgeColumns G0 B0 ((2:ℝ) • D0)
  let E := fun t=> (2:ℝ) • D t + (c t)⁻¹ • edgeCompVec (B t) (x t)
  let F := fun t=>movingEdgeColumns (G t) (B t) (E t)
  let Y := fun t=>gramAnn (G t)
      (vecProd32 (c t • D t+edgeCompVec (B t) (x t))
        (c t • D t+edgeCompVec (B t) (x t)))
  have hET:Tendsto E f (𝓝 ((2:ℝ) • D0)) := by
    simpa [E] using (tendsto_const_nhds.smul hDT).add hsmall
  have hFT:Tendsto F f (𝓝 F0) := movingEdgeColumns_tendsto hG hGT hBT hET
  have hdet := coeffGram_det_ne hInj
  have hdetT := (continuous_id.matrix_det.continuousAt.tendsto.comp
    (continuous_coeffGram.continuousAt.tendsto.comp hFT))
  have hne : ∀ᶠ t in f,(coeffGram (F t)).det≠0 := hdetT.eventually_ne hdet
  have hlin : ∀ᶠ t in f,LinearIndependent ℝ (F t) := hne.mono fun t ht=>by
    have hunit : IsUnit (coeffGram (F t)).det := isUnit_iff_ne_zero.mpr ht
    have hinj : Function.Injective (coeffGram (F t)).mulVec :=
      Matrix.mulVec_injective_iff_isUnit.mpr ((coeffGram (F t)).isUnit_iff_isUnit_det.mpr hunit)
    apply Matrix.mulVec_injective_iff.mp
    intro a b h
    change coeffColumns (F t) *ᵥ a=coeffColumns (F t) *ᵥ b at h
    apply hinj
    rw [coeffGram,←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,h]
  have hEq : ∀ᶠ t in f,Y t=edgeCompVec (F t) (c t • x t) := by
    filter_upwards [hc,hD2] with t ht hDt
    let R := edgeCompVec (B t) (x t)
    have hComp : edgeCompVec (B t) (c t • x t)=c t • R := by
      unfold R edgeCompVec
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Pi.smul_apply,smul_smul]
      rfl
    have hFsum : edgeCompVec (F t) (c t • x t)=gramAnn (G t) (vecProd32 (E t) (c t • R)) := by
      rw [←hComp,vecProd32_sum_right]
      unfold F movingEdgeColumns edgeCompVec
      rw [map_sum]
      simp only [map_smul]
    rw [hFsum]
    unfold Y E
    change gramAnn (G t) (vecProd32 (c t • D t+R) (c t • D t+R))=
      gramAnn (G t) (vecProd32 ((2:ℝ) • D t+(c t)⁻¹ • R) (c t • R))
    simp only [vecProd32_add_left,vecProd32_add_right,vecProd32_smul_left,vecProd32_smul_right,
      map_add,map_smul,hDt,smul_zero,zero_add,vecProd32_comm R (D t)]
    rw [smul_add,smul_smul,smul_smul,mul_inv_cancel₀ ht,one_smul]
    module
  have hsol : ∀ᶠ t in f,c t • x t=edgeLeftInverse (F t)*ᵥ Y t := by
    filter_upwards [hEq,hlin] with t he hi
    rw [he,edgeLeftInverse_exact hi]
  have hL := (edgeLeftInverse_continuousAt hInj).tendsto.comp hFT
  have hmv : Continuous (fun z:Matrix (Fin r) (Fin 33) ℝ × E32=>z.1*ᵥ z.2) := by
    apply continuous_pi
    intro i
    change Continuous (fun z:Matrix (Fin r) (Fin 33) ℝ × E32=>∑ j:Fin 33,z.1 i j*z.2 j)
    exact continuous_finsetSum _ (fun j _=>((continuous_apply j).comp
      ((continuous_apply i).comp (continuous_fst : Continuous (Prod.fst : Matrix (Fin r) (Fin 33) ℝ × E32 → Matrix (Fin r) (Fin 33) ℝ)))).mul ((continuous_apply j).comp continuous_snd))
  exact (hmv.continuousAt.tendsto.comp (hL.prodMk_nhds hY)).congr' (hsol.mono fun t ht=>ht.symm)

#print axioms moving_edge_scaled_coordinates_limit
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart4

-- Source DropUnion.ACEdgeCompetitor
section PhysicalPart5
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Polynomial
noncomputable section
lemma aM16 (p:PrefixParams) (a b ω:ℝ) {P:ℝ[X]} (hP:P∈EPlus_sub) :
    (M_A_poly p a b ω P).coeff 16=1 := by
  unfold M_A_poly
  rw [show (16:ℕ)=12+4 by decide,
    coeff_top_mul
      (hasCap_add (hasCap_add (hasCap_T p) (hasCap_mono (by decide) (hasCap_C_mul ω (hasCap_H p))))
        (hasCap_mono (by decide) (ePlus_cap4 P hP))) (hasCap_monicQuartic a b)]
  simp only [coeff_add,coeff_C_mul,coeff_T_12,hasCap_H p 12 (by decide),ePlus_cap4 P hP 12 (by decide),
    mul_zero,add_zero,monicQuartic4,mul_one]

lemma aOld_low_mem_V (p:PrefixParams) (a b ω:ℝ) {P R:ℝ[X]} (hP:P∈EPlus_sub)
    (hR:HasCap 14 R) (hm:R∈aOld p a b ω P) : R∈V_sub p := by
  obtain ⟨v,hv,w,hw,he⟩ := Submodule.mem_sup.mp hm
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hw
  have hh := congrArg (fun x:ℝ[X]=>x.coeff 16) he
  rw [coeff_add,poly_coeff_smul,(mem_V_sub_props p hv).1 16 (by decide),
    aM16 p a b ω hP,hR 16 (by decide),zero_add,mul_one] at hh
  subst c
  simpa [←he] using hv

theorem aEdge_X_mul_complement_injective (p:PrefixParams) (a b ω:ℝ) {P:ℝ[X]} (hP:P∈EPlus_sub)
    {q j k l:ℝ} (hm:X*aN p q j (eplusPoly k l 0)∈aOld p a b ω P) :
    q=0 ∧ j=0 ∧ k=0 ∧ l=0 := by
  have hE : eplusPoly k l 0∈EPlus_sub := (mem_EPlus_iff _).mpr ⟨k,l,0,rfl⟩
  have hV := aOld_low_mem_V p a b ω hP (hasCap_mono (by decide) (hasCap_mul hasCap_X (aN_cap p q j hE))) hm
  have h13 := (mem_V_sub_props p hV).1 13 (by decide)
  rw [show (13:ℕ)=1+12 by decide,coeff_top_mul hasCap_X (aN_cap p q j hE),coeff_X,aN12 p q j hE] at h13
  norm_num at h13
  subst q
  have he : X*aN p 0 j (eplusPoly k l 0)=X*(C j*H_drop p+C k*Q_poly+C l*S_poly) := by
    unfold aN eplusPoly; simp [add_assoc]
  rw [he] at hV
  exact ⟨rfl,cEdge_X_mul_complement_injective p hV⟩

theorem aEdge_S_mul_complement_injective (p:PrefixParams) (a b ω:ℝ) {P:ℝ[X]} (hP:P∈EPlus_sub)
    {q j k m:ℝ} (hm:S_poly*aN p q j (eplusPoly k 0 m)∈aOld p a b ω P) :
    q=0 ∧ j=0 ∧ k=0 ∧ m=0 := by
  have hE : eplusPoly k 0 m∈EPlus_sub := (mem_EPlus_iff _).mpr ⟨k,0,m,rfl⟩
  have hV := aOld_low_mem_V p a b ω hP (hasCap_mul hasCap_S (aN_cap p q j hE)) hm
  have h14 := (mem_V_sub_props p hV).1 14 (by decide)
  rw [show (14:ℕ)=2+12 by decide,coeff_top_mul hasCap_S (aN_cap p q j hE),
    show S_poly.coeff 2=1 by simp [S_poly,coeff_X_pow],aN12 p q j hE,one_mul] at h14
  subst q
  have he : S_poly*aN p 0 j (eplusPoly k 0 m)=S_poly*(C j*H_drop p+C k*Q_poly+C m*X) := by
    unfold aN eplusPoly; simp [add_assoc]
  rw [he] at hV
  exact ⟨rfl,cEdge_S_mul_complement_injective p hV⟩

/-- Exact original A X-end cannot be a finite square, including degenerate j=q=0. -/
theorem aEdge_Xend_no_finite (p:PrefixParams) (hD:p.D0_drop≠0) (a b ω:ℝ)
    {P E F:ℝ[X]} (hP:P∈EPlus_sub) (hE:E∈EPlus_sub) (hF:F∈EPlus_sub)
    {q j kT kH:ℝ} (hk:kT≠0) :
    aN p q j E ^2-X*aN p kT kH F∉aOld p a b ω P := by
  intro hm
  have hXcap := hasCap_mul hasCap_X (aN_cap p kT kH hF)
  have h24 := aOld_cap16 p a b ω hP hm 24 (by decide)
  rw [coeff_sub,hXcap 24 (by decide),sub_zero,pow_two,show (24:ℕ)=12+12 by decide,
    coeff_top_mul (aN_cap p q j hE) (aN_cap p q j hE),aN12 p q j hE] at h24
  have hq:q=0 := mul_self_eq_zero.mp h24
  subst q
  obtain ⟨v,hv,w,hw,hvw⟩ := Submodule.mem_sup.mp hm
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hw
  let e := monicQuartic a b
  let G := -C kT*X-C c*e
  let R := lowTail p j E-X*lowN p kH F-C c*((C ω*H_drop p+P)*e)
  have hXmem : X∈EPlus_sub := Submodule.subset_span (by simp)
  have hG : G∈EPlus_sub := by
    unfold G
    rw [←map_neg,←poly_smul,←poly_smul]
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hXmem)
      (Submodule.smul_mem _ _ (ePlus_monicQuartic a b))
  have ht := hasCap_mul (hasCap_add (hasCap_C_mul ω (hasCap_H p))
    (hasCap_mono (by decide) (ePlus_cap4 P hP))) (hasCap_monicQuartic a b)
  have htail11 : ((C ω*H_drop p+P)*e).coeff 11=0 := by
    rw [add_mul,mul_assoc,coeff_add,coeff_C_mul,H_ePlus_coeff11 p (ePlus_monicQuartic a b),
      hasCap_mul (ePlus_cap4 P hP) (hasCap_monicQuartic a b) 11 (by decide),mul_zero,zero_add]
  have hXlow := hasCap_mul hasCap_X (lowN_cap8 p kH hF)
  have hR := cap12_zero11_sub (cap12_zero11_sub (lowTail_spec p j hE)
    ⟨hasCap_mono (by decide) hXlow,hXlow 11 (by decide)⟩)
      ⟨hasCap_C_mul c ht,by rw [coeff_C_mul,htail11,mul_zero]⟩
  have hForm : T_drop p*G+C (j^2)*H_drop p^2+R=v := by
    have hv_eq : v=aN p 0 j E^2-X*aN p kT kH F-c • M_A_poly p a b ω P := by rw [←hvw]; ring
    rw [hv_eq,poly_smul]
    have hN:aN p 0 j E=lowN p j E := by simp [aN,lowN]
    rw [hN,lowN_square p j E]
    unfold G R e M_A_poly aN lowN
    ring
  have hz := (T_ePlus_Hsq_separate p hD hG (j^2) hR.1 hR.2 (hForm ▸ hv)).1
  have h4 := congrArg (fun x:ℝ[X]=>x.coeff 4) hz
  have h1 := congrArg (fun x:ℝ[X]=>x.coeff 1) hz
  change (-C kT*X-C c*monicQuartic a b).coeff 4=0 at h4
  change (-C kT*X-C c*monicQuartic a b).coeff 1=0 at h1
  simp only [neg_mul,coeff_sub,coeff_neg,coeff_C_mul,coeff_X,monicQuartic4] at h4 h1
  norm_num at h4 h1
  apply hk
  rw [show c=0 by linarith] at h1
  linarith

/-- A's X-end (nonzero T direction) cannot equal any S-end at the same actual old space. -/
theorem aEdge_Xend_no_Send (p:PrefixParams) (a b ω:ℝ)
    {P E F:ℝ[X]} (hP:P∈EPlus_sub) (hE:E∈EPlus_sub) (hF:F∈EPlus_sub)
    {q j r k:ℝ} (hq:q≠0) :
    X*aN p q j E-S_poly*aN p r k F∉aOld p a b ω P := by
  intro hm
  have hX := hasCap_mul hasCap_X (aN_cap p q j hE)
  have hS := hasCap_mul hasCap_S (aN_cap p r k hF)
  have hV := aOld_low_mem_V p a b ω hP (hasCap_sub (hasCap_mono (by decide) hX) hS) hm
  have h14 := (mem_V_sub_props p hV).1 14 (by decide)
  rw [coeff_sub,hX 14 (by decide),show (14:ℕ)=2+12 by decide,coeff_top_mul hasCap_S (aN_cap p r k hF),
    show S_poly.coeff 2=1 by simp [S_poly,coeff_X_pow],aN12 p r k hF,one_mul] at h14
  have hr:r=0 := by linarith
  subst r
  have hS' : HasCap 10 (S_poly*aN p 0 k F) := by
    rw [show aN p 0 k F=lowN p k F by simp [aN,lowN]]
    exact hasCap_mul hasCap_S (lowN_cap8 p k hF)
  have h13 := (mem_V_sub_props p hV).1 13 (by decide)
  rw [coeff_sub,hS' 13 (by decide),sub_zero,show (13:ℕ)=1+12 by decide,
    coeff_top_mul hasCap_X (aN_cap p q j hE),coeff_X,aN12 p q j hE] at h13
  norm_num at h13
  exact hq h13

/-- C's actual X-end nonzero H direction cannot equal a finite square modulo V. -/
theorem cEdge_Xend_no_finite (p:PrefixParams) {E F:ℝ[X]} (hE:E∈EPlus_sub) (hF:F∈EPlus_sub)
    {j k:ℝ} (hk:k≠0) :
    lowN p j E ^2-X*lowN p k F∉V_sub p := by
  intro hm
  have hc:= (mem_V_sub_props p hm).1
  have hX:=hasCap_mul hasCap_X (lowN_cap8 p k hF)
  have h16:=hc 16 (by decide)
  rw [coeff_sub,hX 16 (by decide),sub_zero,pow_two,show (16:ℕ)=8+8 by decide,
    coeff_top_mul (lowN_cap8 p j hE) (lowN_cap8 p j hE),lowN8 p j hE] at h16
  have hj:j=0 := mul_self_eq_zero.mp h16
  subst j
  have hE2:HasCap 8 (lowN p 0 E^2) := by
    rw [show lowN p 0 E=E by simp [lowN],pow_two]
    exact hasCap_mul (ePlus_cap4 E hE) (ePlus_cap4 E hE)
  have h12 : (lowN p 0 E^2-X*lowN p k F).coeff 12=0 :=
    hasCap_sub (hasCap_mono (by decide) hE2) hX 12 (by decide)
  have h9 := ((mem_V_sub_props p hm).2.2 h12).2.1
  rw [coeff_sub,hE2 9 (by decide),show (9:ℕ)=1+8 by decide,
    coeff_top_mul hasCap_X (lowN_cap8 p k hF),coeff_X,lowN8 p k hF] at h9
  norm_num at h9
  exact hk h9

/-- C's X-end nonzero H direction cannot equal any S-end modulo V. -/
theorem cEdge_Xend_no_Send (p:PrefixParams) {E F:ℝ[X]} (hE:E∈EPlus_sub) (hF:F∈EPlus_sub)
    {j k:ℝ} (hj:j≠0) :
    X*lowN p j E-S_poly*lowN p k F∉V_sub p := by
  intro hm
  have hX:=hasCap_mul hasCap_X (lowN_cap8 p j hE)
  have hS:=hasCap_mul hasCap_S (lowN_cap8 p k hF)
  have h12 : (X*lowN p j E-S_poly*lowN p k F).coeff 12=0 :=
    hasCap_sub (hasCap_mono (by decide) hX) hS 12 (by decide)
  have h10 := ((mem_V_sub_props p hm).2.2 h12).1
  rw [coeff_sub,hX 10 (by decide),show (10:ℕ)=2+8 by decide,
    coeff_top_mul hasCap_S (lowN_cap8 p k hF),show S_poly.coeff 2=1 by simp [S_poly,coeff_X_pow],
    lowN8 p k hF,one_mul] at h10
  have hk:k=0 := by linarith
  subst k
  have hS' : HasCap 6 (S_poly*lowN p 0 F) := by
    rw [show lowN p 0 F=F by simp [lowN]]
    exact hasCap_mul hasCap_S (ePlus_cap4 F hF)
  have h9 := ((mem_V_sub_props p hm).2.2 h12).2.1
  rw [coeff_sub,hS' 9 (by decide),sub_zero,show (9:ℕ)=1+8 by decide,
    coeff_top_mul hasCap_X (lowN_cap8 p j hE),coeff_X,lowN8 p j hE] at h9
  norm_num at h9
  exact hj h9

#print axioms aEdge_Xend_no_Send
#print axioms cEdge_Xend_no_finite
#print axioms cEdge_Xend_no_Send
#print axioms aEdge_X_mul_complement_injective
#print axioms aEdge_S_mul_complement_injective
#print axioms aEdge_Xend_no_finite
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart5

-- Source DropUnion.ActualMovingEdgeColumns
section PhysicalPart6
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section

lemma edgeCompVec_poly {r:ℕ} (B:Fin r→ℝ[X]) (x:Fin r→ℝ) :
    edgeCompVec (fun i=>polyToE32 (B i)) x=polyToE32 (∑ i:Fin r,x i • B i) := by
  unfold edgeCompVec
  rw [map_sum]
  simp only [map_smul]

theorem actual_edgeColumns_independent {r s:ℕ} {G:Fin s→E32} (hG:LinearIndependent ℝ G)
    {U:Submodule ℝ ℝ[X]} (hU:Submodule.span ℝ (Set.range G)=Submodule.map polyToE32 U)
    (hUcap:∀ P∈U,HasCap 32 P) {D:ℝ[X]} (hD:HasCap 2 D)
    {B:Fin r→ℝ[X]} (hB:∀ i,HasCap 12 (B i))
    (hInj:∀ x:Fin r→ℝ,D*(∑ i:Fin r,x i • B i)∈U → x=0) :
    LinearIndependent ℝ (movingEdgeColumns G (fun i=>polyToE32 (B i)) ((2:ℝ) • polyToE32 D)) := by
  rw [Fintype.linearIndependent_iff]
  intro x hx
  let R:ℝ[X] := ∑ i:Fin r,x i • B i
  have hR:HasCap 12 R := by
    intro k hk
    unfold R
    rw [coeff_sum_finset]
    apply Finset.sum_eq_zero
    intro i _
    rw [poly_coeff_smul,hB i k hk,mul_zero]
  have hsum :
    (∑ i:Fin r,x i • movingEdgeColumns G (fun i=>polyToE32 (B i)) ((2:ℝ) • polyToE32 D) i)=
      (2:ℝ) • gramAnn G (polyToE32 (D*R)) := by
    change edgeCompVec (movingEdgeColumns G (fun i=>polyToE32 (B i)) ((2:ℝ) • polyToE32 D)) x=_
    have hlin:edgeCompVec (movingEdgeColumns G (fun i=>polyToE32 (B i)) ((2:ℝ) • polyToE32 D)) x=
        gramAnn G (vecProd32 ((2:ℝ) • polyToE32 D) (edgeCompVec (fun i=>polyToE32 (B i)) x)) := by
      rw [vecProd32_sum_right]
      unfold movingEdgeColumns edgeCompVec
      rw [map_sum]
      simp only [map_smul]
    rw [hlin,edgeCompVec_poly,vecProd32_smul_left,
      vecProd32_poly D R (hasCap_mono (by decide) hD) (hasCap_mono (by decide) hR),map_smul]
  rw [hsum] at hx
  have hz : gramAnn G (polyToE32 (D*R))=0 := (smul_eq_zero.mp hx).resolve_left (by norm_num)
  have hm := (gramAnn_ker_iff hG _).mp hz
  rw [hU] at hm
  obtain ⟨P,hP,hEq⟩ := Submodule.mem_map.mp hm
  have hpoly : P=D*R := by
    have he := congrArg vecPoly32 hEq
    rw [vecPoly32_polyToE32 (hUcap P hP),vecPoly32_polyToE32
      (hasCap_mono (by decide) (hasCap_mul hD hR))] at he
    exact he
  rw [hpoly] at hP
  intro i; exact congrFun (hInj x hP) i

def aEdgeCompPoly (p:PrefixParams) (isS:Bool) : Fin 4→ℝ[X] :=
  ![T_drop p,H_drop p,Q_poly,if isS then X else S_poly]
def cEdgeCompPoly (p:PrefixParams) (isS:Bool) : Fin 3→ℝ[X] :=
  ![H_drop p,Q_poly,if isS then X else S_poly]
def edgeAxis (isS:Bool) : ℝ[X] := if isS then S_poly else X

lemma aEdgeCompPoly_cap (p:PrefixParams) (isS:Bool) (i:Fin 4) :
    HasCap 12 (aEdgeCompPoly p isS i) := by
  fin_cases i
  · exact hasCap_T p
  · exact hasCap_mono (by decide) (hasCap_H p)
  · exact hasCap_mono (by decide) hasCap_Q
  · cases isS
    · exact hasCap_mono (by decide) hasCap_S
    · exact hasCap_mono (by decide) hasCap_X
lemma cEdgeCompPoly_cap (p:PrefixParams) (isS:Bool) (i:Fin 3) :
    HasCap 12 (cEdgeCompPoly p isS i) := by
  fin_cases i
  · exact hasCap_mono (by decide) (hasCap_H p)
  · exact hasCap_mono (by decide) hasCap_Q
  · cases isS
    · exact hasCap_mono (by decide) hasCap_S
    · exact hasCap_mono (by decide) hasCap_X
lemma edgeAxis_cap (isS:Bool) : HasCap 2 (edgeAxis isS) := by
  cases isS
  · exact hasCap_mono (by decide) hasCap_X
  · exact hasCap_S

theorem aActualEdgeColumns_injective (p:PrefixParams) (a b ω:ℝ) {P:ℝ[X]} (hP:P∈EPlus_sub)
    (isS:Bool) {s:ℕ} {G:Fin s→E32} (hG:LinearIndependent ℝ G)
    (hU:Submodule.span ℝ (Set.range G)=Submodule.map polyToE32 (aOld p a b ω P)) :
    LinearIndependent ℝ (movingEdgeColumns G (fun i=>polyToE32 (aEdgeCompPoly p isS i))
      ((2:ℝ) • polyToE32 (edgeAxis isS))) := by
  apply actual_edgeColumns_independent hG hU
    (fun P' hP'=>hasCap_mono (by decide) (aOld_cap16 p a b ω hP hP'))
    (edgeAxis_cap isS) (aEdgeCompPoly_cap p isS)
  intro x hx
  cases isS
  · have he : ∑ i:Fin 4,x i • aEdgeCompPoly p false i =
      aN p (x 0) (x 1) (eplusPoly (x 2) (x 3) 0) := by
        simp [Fin.sum_univ_succ,aEdgeCompPoly,aN,eplusPoly,poly_smul,add_assoc]
    rw [he] at hx
    obtain ⟨h0,h1,h2,h3⟩ := aEdge_X_mul_complement_injective p a b ω hP hx
    funext i; fin_cases i <;> assumption
  · have he : ∑ i:Fin 4,x i • aEdgeCompPoly p true i =
      aN p (x 0) (x 1) (eplusPoly (x 2) 0 (x 3)) := by
        simp [Fin.sum_univ_succ,aEdgeCompPoly,aN,eplusPoly,poly_smul,add_assoc]
    rw [he] at hx
    obtain ⟨h0,h1,h2,h3⟩ := aEdge_S_mul_complement_injective p a b ω hP hx
    funext i; fin_cases i <;> assumption

theorem cActualEdgeColumns_injective (p:PrefixParams) (isS:Bool)
    {s:ℕ} {G:Fin s→E32} (hG:LinearIndependent ℝ G)
    (hU:Submodule.span ℝ (Set.range G)=Submodule.map polyToE32 (V_sub p)) :
    LinearIndependent ℝ (movingEdgeColumns G (fun i=>polyToE32 (cEdgeCompPoly p isS i))
      ((2:ℝ) • polyToE32 (edgeAxis isS))) := by
  apply actual_edgeColumns_independent hG hU
    (fun P' hP'=>hasCap_mono (by decide) (mem_V_sub_props p hP').1)
    (edgeAxis_cap isS) (cEdgeCompPoly_cap p isS)
  intro x hx
  cases isS
  · have he : ∑ i:Fin 3,x i • cEdgeCompPoly p false i =
      C (x 0)*H_drop p+C (x 1)*Q_poly+C (x 2)*S_poly := by
        simp [Fin.sum_univ_succ,cEdgeCompPoly,poly_smul,add_assoc]
    rw [he] at hx
    obtain ⟨h0,h1,h2⟩ := cEdge_X_mul_complement_injective p hx
    funext i; fin_cases i <;> assumption
  · have he : ∑ i:Fin 3,x i • cEdgeCompPoly p true i =
      C (x 0)*H_drop p+C (x 1)*Q_poly+C (x 2)*X := by
        simp [Fin.sum_univ_succ,cEdgeCompPoly,poly_smul,add_assoc]
    rw [he] at hx
    obtain ⟨h0,h1,h2⟩ := cEdge_S_mul_complement_injective p hx
    funext i; fin_cases i <;> assumption

#print axioms aActualEdgeColumns_injective
#print axioms cActualEdgeColumns_injective
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart6
