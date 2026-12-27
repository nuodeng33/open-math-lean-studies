module
public import Ch4Geom.M021
public import Ch4Geom.M015
public import Ch4Geom.M009
public import Ch4Geom.M016

-- Source BGeneralFiniteU
section PhysicalPart1
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Polynomial Set
noncomputable section
set_option maxHeartbeats 700000

/-- Actual finite fifth, with all three original free coefficients of ψ retained. -/
def genFiniteM (p : PrefixParams) (ρ a s x : ℝ) (l : Fin 3→ℝ) : ℝ[X] :=
  M_B_poly p ρ (eplusPoly a s x) (eplusPoly (l 0) (l 1) (l 2))

def genFiniteY (p : PrefixParams) (ρ a s x : ℝ) : ℝ[X] :=
  C ρ*H_drop p+eplusPoly a s x

theorem genFiniteM_cap (p : PrefixParams) (ρ a s x : ℝ) (l : Fin 3→ℝ) :
    HasCap 20 (genFiniteM p ρ a s x l) ∧ (genFiniteM p ρ a s x l).coeff 20=1 := by
  let A:=T_drop p+genFiniteY p ρ a s x
  let B:=H_drop p+eplusPoly (l 0) (l 1) (l 2)
  have ha : HasCap 12 A := hasCap_add (hasCap_T p) (hasCap_mono (by decide)
    (hasCap_add (hasCap_C_mul _ (hasCap_H p)) (hasCap_mono (by decide) (hasCap_eplus _ _ _))))
  have hb : HasCap 8 B := hasCap_add (hasCap_H p) (hasCap_mono (by decide) (hasCap_eplus _ _ _))
  have hA : A.coeff 12=1 := by
    unfold A genFiniteY
    rw [coeff_add,coeff_T_12,coeff_add,coeff_C_mul,hasCap_H p 12 (by decide),
      hasCap_eplus _ _ _ 12 (by decide)]; ring
  have hB : B.coeff 8=1 := by
    unfold B
    rw [coeff_add,coeff_H_8,hasCap_eplus _ _ _ 8 (by decide),add_zero]
  have he : genFiniteM p ρ a s x l=A*B := by unfold genFiniteM M_B_poly A B genFiniteY; ring
  rw [he]
  exact ⟨hasCap_mul ha hb,by rw [coeff_top_mul ha hb,hA,hB,mul_one]⟩

/-- Actual finite U recovery remains injective at c=0 when K≠0 and W≠Y,
exactly the original guards used by the finite detour. -/
theorem genFiniteU_kernel (p : PrefixParams) (hD : p.D0_drop≠0)
    (ρ a s x : ℝ) (l : Fin 3→ℝ)
    (hK : K_drop p (eplusPoly (l 0) (l 1) (l 2))≠0)
    (d : Fin 5→ℝ) (w : Fin 4→ℝ)
    (hWY : genSeamW p w≠genFiniteY p ρ a s x)
    (c : ℝ) (q : ℝ[X]) (hq : q∈V_sub p)
    (he : genSeamU p d*(T_drop p+genSeamW p w)=C c*genFiniteM p ρ a s x l+q) :
    genSeamU p d=0 := by
  let M := genFiniteM p ρ a s x l
  let W := genSeamW p w
  let U := genSeamU p d
  have hM := genFiniteM_cap p ρ a s x l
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
    have hMg : M=M_B_seam_poly p ρ (eplusPoly a s x)
        (eplusPoly (l 0) (l 1) (l 2)) (polyOf3 0) := by
      unfold M genFiniteM M_B_poly M_B_seam_poly
      simp [polyOf3]
    obtain ⟨hLP,hρ⟩ := genSeamHigh_general p hD ρ a s x l 0 q' hq'
    rw [←hMg] at hLP hρ
    obtain ⟨hLP',hρ'⟩ := genSeamHigh_general p hD (w 3) (w 2) (w 1) (w 0) l' 0 0 (Submodule.zero_mem _)
    change genSeamHighLprime p (P+0)=l'+(w 3) • ![1,p.h-p.delta,p.B-p.eps] at hLP'
    change genSeamRhoRead p (P+0)=w 3 at hρ'
    rw [add_zero,hP,hρ] at hρ'
    rw [add_zero,hP,hLP,←hρ'] at hLP'
    have hl : l=l' := add_right_cancel hLP'
    let L := eplusPoly (l 0) (l 1) (l 2)
    let Y := genFiniteY p ρ a s x
    have hrem : (H_drop p+L)*(W-Y)=q' := by
      unfold P M genFiniteM M_B_poly M_B_seam_poly at hP
      have hz : polyOf3 (0 : Fin 3→ℝ)=0 := by simp [polyOf3]
      rw [hz,add_zero,←hl] at hP
      have hW : T_drop p+C (w 3)*H_drop p+eplusPoly (w 2) (w 1) (w 0)=T_drop p+W := by unfold W genSeamW; ring
      rw [hW] at hP
      change (T_drop p+W)*(H_drop p+L)=(T_drop p+C ρ*H_drop p+eplusPoly a s x)*(H_drop p+L)+q' at hP
      unfold Y genFiniteY
      linear_combination hP
    have hY : Y∈V8Plus_sub p := (mem_V8Plus_iff p _).mpr ⟨ρ,a,s,x,rfl⟩
    have hWYmem : W-Y∈V8Plus_sub p := Submodule.sub_mem _ (genSeamW_mem p w) hY
    have hA : T_drop p+Y∈V_sub p := by
      simpa [Y,genFiniteY,genSeamU,add_assoc] using genSeamU_mem p ![x,s,a,ρ,1]
    have heq : M*(W-Y)=(T_drop p+Y)*q' := by
      unfold M genFiniteM M_B_poly
      change (T_drop p+C ρ*H_drop p+eplusPoly a s x)*(H_drop p+L)*(W-Y)=_
      rw [←hrem]
      unfold Y genFiniteY
      ring
    have hmem : M*(W-Y)∈V2_sub p := by
      rw [heq]
      exact Submodule.subset_span ⟨_,hA,_,hq',rfl⟩
    have hz := B_mul_mod_V2_injective p ((mem_EPlus_iff _).mpr ⟨a,s,x,rfl⟩)
      ((mem_EPlus_iff _).mpr ⟨l 0,l 1,l 2,rfl⟩) hK hWYmem hmem
    exact False.elim (hWY (sub_eq_zero.mp hz))

#print axioms genFiniteM_cap
#print axioms genFiniteU_kernel
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart1

-- Source BGeneralFiniteWRead
section PhysicalPart2
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Polynomial Matrix
noncomputable section
set_option maxHeartbeats 600000

theorem genFiniteWColumns_independent (p : PrefixParams) (hD : p.D0_drop≠0)
    (ρ a s x : ℝ) (l : Fin 3→ℝ)
    (hK : K_drop p (eplusPoly (l 0) (l 1) (l 2))≠0) :
    LinearIndependent ℝ (movingEdgeColumns (aV2Frame p) (genSeamWFrame p)
       (polyToE32 (genFiniteM p ρ a s x l))) := by
  let G := aV2Frame p
  let M := genFiniteM p ρ a s x l
  have hG : LinearIndependent ℝ G := centered_V2_vecBasis_independent p hD
  rw [Fintype.linearIndependent_iff]
  intro w hw
  have he := edgeCompVec_ann_mul G (genSeamWFrame p) (polyToE32 M) w
  rw [genSeamWFrame_eq,vecProd32_poly _ _ (hasCap_mono (by decide) (genFiniteM_cap p ρ a s x l).1)
    (hasCap_mono (by decide) (genSeamW_cap p w))] at he
  change edgeCompVec (movingEdgeColumns G (genSeamWFrame p) (polyToE32 M)) w=0 at hw
  rw [hw] at he
  have hm : polyToE32 (M*genSeamW p w)∈Submodule.map polyToE32 (V2_sub p) := by
    rw [←aV2Frame_span]
    exact (gramAnn_ker_iff hG _).mp he
  obtain ⟨q,hq,hqeq⟩ := Submodule.mem_map.mp hm
  have hEq := polyToE32_inj_cap32 (hasCap_mono (by decide) (V2_cap24 p hq))
    (hasCap_mono (by decide) (hasCap_mul (genFiniteM_cap p ρ a s x l).1 (genSeamW_cap p w))) hqeq
  rw [hEq] at hq
  have hψ : eplusPoly a s x∈EPlus_sub := (mem_EPlus_iff _).mpr ⟨a,s,x,rfl⟩
  have hL : eplusPoly (l 0) (l 1) (l 2)∈EPlus_sub := (mem_EPlus_iff _).mpr ⟨l 0,l 1,l 2,rfl⟩
  have hz := B_mul_mod_V2_injective p hψ hL hK (genSeamW_mem p w) hq
  have hz' : genSeamW p w=genSeamW p 0 := by rw [hz]; simp [genSeamW,eplusPoly]
  have hw0 := genSeamW_injective p hz'
  intro i; exact congrFun hw0 i

def genFiniteZ (p : PrefixParams) (ρ a s x : ℝ) (l : Fin 3→ℝ)
    (u : Fin 5→ℝ) (w : Fin 4→ℝ) : ℝ[X] :=
  (genFiniteM p ρ a s x l+genSeamU p u)*(T_drop p+genSeamW p w)

theorem genFiniteM_mem_V2 (p : PrefixParams) (ρ a s x : ℝ) (l : Fin 3→ℝ) :
    genFiniteM p ρ a s x l∈V2_sub p := by
  have hA : T_drop p+C ρ*H_drop p+eplusPoly a s x∈V_sub p := by
    simpa [genSeamU] using genSeamU_mem p ![x,s,a,ρ,1]
  have hB : H_drop p+eplusPoly (l 0) (l 1) (l 2)∈V_sub p := by
    simpa [genSeamU] using genSeamU_mem p ![l 2,l 1,l 0,1,0]
  exact Submodule.subset_span ⟨_,hA,_,hB,rfl⟩

/-- The actual continuous-matrix formula for the four last-factor
coordinates, evaluated on the original canonical degree-32 column. -/
theorem genFiniteWRead_exact (p : PrefixParams) (hD : p.D0_drop≠0)
    (ρ a s x : ℝ) (l : Fin 3→ℝ)
    (hK : K_drop p (eplusPoly (l 0) (l 1) (l 2))≠0)
    (u : Fin 5→ℝ) (w : Fin 4→ℝ) (c : ℝ) (q : ℝ[X]) (hq : q∈V_sub p) :
    let M:=genFiniteM p ρ a s x l
    genSeamWRead p M (genFiniteZ p ρ a s x l u w+C c*M+q)=w := by
  intro M
  let Y := genFiniteZ p ρ a s x l u w+C c*M+q
  let G := aV2Frame p
  have hG : LinearIndependent ℝ G:=centered_V2_vecBasis_independent p hD
  have hU : genSeamU p u*(T_drop p+genSeamW p w)∈V2_sub p :=
    Submodule.subset_span ⟨_,genSeamU_mem p u,_,genSeamWplusT_mem p w,rfl⟩
  have hM : C c*M∈V2_sub p := by rw [←smul_eq_C_mul]; exact Submodule.smul_mem _ _ (genFiniteM_mem_V2 p ρ a s x l)
  have hRest : Y-M*T_drop p-M*genSeamW p w∈V2_sub p := by
    have he : Y-M*T_drop p-M*genSeamW p w=genSeamU p u*(T_drop p+genSeamW p w)+C c*M+q := by unfold Y genFiniteZ; change (M+genSeamU p u)*(T_drop p+genSeamW p w)+C c*M+q-M*T_drop p-M*genSeamW p w=_; ring
    rw [he]
    exact Submodule.add_mem _ (Submodule.add_mem _ hU hM) (genSeamV_le_V2 p hq)
  have hz : gramAnn G (polyToE32 (Y-M*T_drop p-M*genSeamW p w))=0 :=
    (gramAnn_ker_iff hG _).mpr (by rw [aV2Frame_span]; exact Submodule.mem_map_of_mem hRest)
  rw [map_sub,map_sub,sub_eq_zero] at hz
  have he := edgeCompVec_ann_mul G (genSeamWFrame p) (polyToE32 M) w
  rw [genSeamWFrame_eq,vecProd32_poly _ _ (hasCap_mono (by decide) (genFiniteM_cap p ρ a s x l).1)
    (hasCap_mono (by decide) (genSeamW_cap p w))] at he
  change genSeamWRead p M Y=w
  unfold genSeamWRead
  rw [show gramAnn (aV2Frame p) (polyToE32 (Y-M*T_drop p))=edgeCompVec (movingEdgeColumns G (genSeamWFrame p) (polyToE32 M)) w from hz.trans he,
    edgeLeftInverse_exact (genFiniteWColumns_independent p hD ρ a s x l hK)]

#print axioms genFiniteWColumns_independent
#print axioms genFiniteWRead_exact
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart2

-- Source BGeneralFiniteURead
section PhysicalPart3
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Polynomial Matrix
noncomputable section
set_option maxHeartbeats 600000

/-- Any genuine monic-degree-20 fifth extends the original six-prefix frame. -/
theorem genFiniteOldFrame_independent (p:PrefixParams) (M:ℝ[X]) (hM:M.coeff 20=1) :
    LinearIndependent ℝ (genSeamOldFrame p M) := by
  let G:=genSeamOldFrame p M
  let G0:=genSeamOldFrame p (genSeamM p 0 0 0 0 0)
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h := congrFun hc (20:Fin 33)
  rw [Fin.sum_univ_castSucc] at h
  have hlow: ∀ i:Fin 6, G i.castSucc 20=0 := by
    intro i
    unfold G genSeamOldFrame
    rw [Fin.snoc_castSucc]
    change (vBasis p i).coeff 20=0
    exact (mem_V_sub_props p (Submodule.subset_span ⟨i,rfl⟩)).1 _ (by decide)
  have hlast: G (Fin.last 6) 20=1 := by
    unfold G genSeamOldFrame
    rw [Fin.snoc_last]
    exact hM
  change (∑ i:Fin 6, c i.castSucc • G i.castSucc) 20+
    (c (Fin.last 6) • G (Fin.last 6)) 20=0 at h
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,hlow,hlast,mul_zero,Finset.sum_const_zero,zero_add,mul_one] at h
  have he: ∑ i:Fin 7, c i • G0 i=0 := by
    rw [Fin.sum_univ_castSucc, h,zero_smul,add_zero]
    rw [Fin.sum_univ_castSucc, h,zero_smul,add_zero] at hc
    simpa only [G,G0,genSeamOldFrame,Fin.snoc_castSucc] using hc
  exact (Fintype.linearIndependent_iff.mp (genSeamOldFrame_independent p 0 0 0 0 0)) c he

theorem genFiniteUColumns_independent (p : PrefixParams) (hD : p.D0_drop≠0)
    (ρ a s x : ℝ) (l : Fin 3→ℝ)
    (hK : K_drop p (eplusPoly (l 0) (l 1) (l 2))≠0) (w : Fin 4→ℝ)
    (hWY : genSeamW p w≠genFiniteY p ρ a s x) :
    LinearIndependent ℝ (movingEdgeColumns (genSeamOldFrame p (genFiniteM p ρ a s x l)) (genSeamUFrame p)
       (polyToE32 (T_drop p+genSeamW p w))) := by
  let M:=genFiniteM p ρ a s x l
  let G:=genSeamOldFrame p M
  let T:=T_drop p+genSeamW p w
  have hG:=genFiniteOldFrame_independent p _ (genFiniteM_cap p ρ a s x l).2
  have hTcap : HasCap 12 T := hasCap_add (hasCap_T p) (hasCap_mono (by decide) (genSeamW_cap p w))
  rw [Fintype.linearIndependent_iff]
  intro u hu
  have he := edgeCompVec_ann_mul G (genSeamUFrame p) (polyToE32 T) u
  rw [genSeamUFrame_eq,vecProd32_poly _ _ (hasCap_mono (by decide) hTcap)
    (hasCap_mono (by decide) (genSeamU_cap p u))] at he
  change edgeCompVec (movingEdgeColumns G (genSeamUFrame p) (polyToE32 T)) u=0 at hu
  rw [hu] at he
  obtain ⟨c,q,hq,hqeq⟩:=genSeamOldFrame_repr p M _ ((gramAnn_ker_iff hG _).mp he)
  have hEq:=polyToE32_inj_cap32 (hasCap_mono (by decide) (hasCap_mul hTcap (genSeamU_cap p u)))
    (hasCap_add (hasCap_mono (by decide) (hasCap_C_mul _ (genFiniteM_cap p ρ a s x l).1))
      (hasCap_mono (by decide) (mem_V_sub_props p hq).1)) hqeq
  rw [mul_comm] at hEq
  have hz:=genSeamU_zero p u (genFiniteU_kernel p hD ρ a s x l hK u w hWY c q hq hEq)
  intro i; exact congrFun hz i

theorem genFiniteURead_exact (p : PrefixParams) (hD : p.D0_drop≠0)
    (ρ a s x : ℝ) (l : Fin 3→ℝ)
    (hK : K_drop p (eplusPoly (l 0) (l 1) (l 2))≠0) (u : Fin 5→ℝ) (w : Fin 4→ℝ)
    (hWY : genSeamW p w≠genFiniteY p ρ a s x)
    (c : ℝ) (q : ℝ[X]) (hq : q∈V_sub p) :
    let M:=genFiniteM p ρ a s x l
    genSeamURead p M (genFiniteZ p ρ a s x l u w+C c*M+q) w=u := by
  intro M
  let Y:=genFiniteZ p ρ a s x l u w+C c*M+q
  let T:=T_drop p+genSeamW p w
  let G:=genSeamOldFrame p M
  have hG:=genFiniteOldFrame_independent p _ (genFiniteM_cap p ρ a s x l).2
  have hTcap : HasCap 12 T := hasCap_add (hasCap_T p) (hasCap_mono (by decide) (genSeamW_cap p w))
  have hRest : Y-M*T-T*genSeamU p u=C c*M+q := by
    unfold Y genFiniteZ; change (M+genSeamU p u)*T+C c*M+q-M*T-T*genSeamU p u=_; ring
  have hz : gramAnn G (polyToE32 (Y-M*T-T*genSeamU p u))=0 := by
    rw [hRest]
    exact (gramAnn_ker_iff hG _).mpr (genSeamOldFrame_mem p M q hq c)
  rw [map_sub,map_sub,sub_eq_zero] at hz
  have he:=edgeCompVec_ann_mul G (genSeamUFrame p) (polyToE32 T) u
  rw [genSeamUFrame_eq,vecProd32_poly _ _ (hasCap_mono (by decide) hTcap)
    (hasCap_mono (by decide) (genSeamU_cap p u))] at he
  change genSeamURead p M Y w=u
  change edgeLeftInverse (movingEdgeColumns G (genSeamUFrame p) (polyToE32 T)) *ᵥ gramAnn G (polyToE32 (Y-M*T))=u
  rw [show gramAnn G (polyToE32 (Y-M*T))=edgeCompVec (movingEdgeColumns G (genSeamUFrame p) (polyToE32 T)) u from hz.trans he,
    edgeLeftInverse_exact (genFiniteUColumns_independent p hD ρ a s x l hK w hWY)]

#print axioms genFiniteOldFrame_independent
#print axioms genFiniteURead_exact
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart3

-- Source DropUnion.BGeneralSeamPrefixReadout
section PhysicalPart4
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section
set_option maxHeartbeats 1000000

/-- Exact boundary canonical low-row difference, with the actual fixed first six normalized generators. -/
lemma bBoundary_lower_diff (u:Fin 25→ℝ) {P:Mat33} (hP:P∈Gr8)
    (hd:(pivotBlock8 (shapePiv8 .product20) P).det≠0)
    (hfix:∀ i:Fin 8,i.val<6→matVec33 P (normBasis25 .product20 u i)=normBasis25 .product20 u i) : bLowerDiff P u := by
  intro i hi
  let G := normBasis25 .product20 u
  let B := bCanonicalBasis P
  have hrecon := pivotReadBasis8_reconstruct (shapePiv8 .product20) hP hd (hfix i hi)
  change G i=∑ j:Fin 8,G i (shapePiv8 .product20 j) • B j at hrecon
  have hdiag : G i (shapePiv8 .product20 i)=1 := (normPolyBasis25_triangular .product20 u i).2
  rw [←Finset.sum_erase_add _ _ (Finset.mem_univ i),hdiag,one_smul] at hrecon
  have hmem : G i-B i∈firstBasisSpan8 G i.val := by
    rw [ordinary_boundary_prefix_recovery .product20 u hP hd hfix (by omega),hrecon,add_sub_cancel_right]
    apply Submodule.sum_mem
    intro j hj
    by_cases hjlt : j < i
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,hjlt,rfl⟩)
    · have hne : j≠i := (Finset.mem_erase.mp hj).1
      have hjgt : i < j := lt_of_le_of_ne (le_of_not_gt hjlt) (Ne.symm hne)
      have hzero : G i (shapePiv8 .product20 j)=0 := (normPolyBasis25_triangular .product20 u i).1 _ ((wirePolyBasis35_triangular .product20 0).1 hjgt)
      rw [hzero,zero_smul]
      exact Submodule.zero_mem _
  have h := vecPoly32_mem_prefix hmem
  rw [vecPoly32_sub] at h
  change vecPoly32 (polyToE32 (nb u i))-vecPoly32 (bCanonicalBasis P i)∈_ at h
  rwa [vecPoly32_polyToE32 (hasCap_mono ((wirePolyBasis35_triangular .product20 0).2.1 i) (normPolyBasis25_triangular .product20 u i).1)] at h

/-- Exact actual centered seam recovers all eight original prefix scalars and zero actual quartic center. -/
theorem genSeam_prefix_readout (p:PrefixParams) (hD:p.D0_drop≠0) (ρ s x τ:ℝ) (v:Fin 3→ℝ) (u:Fin 5→ℝ) (w:Fin 4→ℝ) :
    bProjectorCenter (genSeamProj p ρ s x τ v u w)=0 ∧
    bProjectorPrefixCoords (genSeamProj p ρ s x τ v u w)=![p.h,p.B,p.chi,p.d0,p.f,p.t6,p.t5,p.t3] := by
  let P := genSeamProj p ρ s x τ v u w
  let u0 := genBPrefix p
  have hD' : bLowerDiff P u0 := bBoundary_lower_diff u0 (genSeamProj_fixes p ρ s x τ v u w).1
    (genSeamProj_pivotDet p ρ s x τ v u w) (genSeam_original_prefix_fixes p hD ρ s x τ v u w)
  constructor
  · rw [bProjectorCenter_cross P u0 hD',bCentered_shift_zero _ (genBPrefix_centered p)]
  · have he := bProjectorPrefixCoords_cross P u0 hD'
    rw [bCenteredPrefix_zero _ (genBPrefix_centered p),genBPrefix_inverse p hD] at he
    funext j
    fin_cases j
    · exact congrArg PrefixParams.h he
    · exact congrArg PrefixParams.B he
    · exact congrArg PrefixParams.chi he
    · exact congrArg PrefixParams.d0 he
    · exact congrArg PrefixParams.f he
    · exact congrArg PrefixParams.t6 he
    · exact congrArg PrefixParams.t5 he
    · exact congrArg PrefixParams.t3 he

#print axioms genSeam_prefix_readout
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart4

-- Source DropUnion.BGeneralSeamFiniteLast
section PhysicalPart5
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Polynomial Set Filter Topology
noncomputable section
set_option maxHeartbeats 1000000

lemma genSeamU_basis_sum (p:PrefixParams) (u:Fin 5→ℝ) : genSeamU p u=∑ i:Fin 5,u i • vPlusBasis p i := by
  unfold genSeamU eplusPoly
  simp [Fin.sum_univ_succ,vPlusBasis,smul_eq_C_mul]
  ring

lemma genSeamU_memPlus (p:PrefixParams) (u:Fin 5→ℝ) : genSeamU p u∈VPlus_sub p := by
  rw [genSeamU_basis_sum]
  exact Submodule.sum_mem _ fun i _=>Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)

theorem genSeamU_surj (p:PrefixParams) {P:ℝ[X]} (hP:P∈VPlus_sub p) : ∃ u:Fin 5→ℝ,genSeamU p u=P := by
  obtain ⟨u,hu⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hP
  exact ⟨u,(genSeamU_basis_sum p u).trans hu⟩

lemma VPlus_le_V (p:PrefixParams) : VPlus_sub p≤V_sub p := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  fin_cases i
  · exact Submodule.subset_span ⟨1,rfl⟩
  · exact Submodule.subset_span ⟨2,rfl⟩
  · exact Submodule.subset_span ⟨3,rfl⟩
  · exact Submodule.subset_span ⟨4,rfl⟩
  · exact Submodule.subset_span ⟨5,rfl⟩

lemma genSeamU_coeff0 (p:PrefixParams) (u:Fin 5→ℝ) : (genSeamU p u).coeff 0=0 := by
  simp [genSeamU,T_drop,H_drop,eplusPoly,Q_poly,S_poly,coeff_zero_eq_eval_zero]

def centeredB_Ucoeff (u:Fin 25→ℝ) : Fin 5→ℝ := ![u 20,u 21+u 24*centeredT2 u,u 22+u 24*centeredT4 u,u 23+u 24*centeredT8 u,u 24]
def centeredB_Wcoeff (u:Fin 25→ℝ) : Fin 4→ℝ := ![u 16,u 17+centeredT2 u,u 18+centeredT4 u,u 19+centeredT8 u]

/-- Genuine normalized finite last product with exactly the original U and W coefficient slots. -/
theorem centered_B_literal_Z (u:Fin 25→ℝ) (hu:u 0=0) : nb u 7=
    (nb u 6+genSeamU (centeredPrefixOfNorm u) (centeredB_Ucoeff u))*(T_drop (centeredPrefixOfNorm u)+genSeamW (centeredPrefixOfNorm u) (centeredB_Wcoeff u)) := by
  change (normT .product20 u+C (u 16)*normX .product20 u+C (u 17)*normS .product20 u+C (u 18)*normQ .product20 u+C (u 19)*normH .product20 u)*
    (nb u 6+C (u 20)*normX .product20 u+C (u 21)*normS .product20 u+C (u 22)*normQ .product20 u+C (u 23)*normH .product20 u+C (u 24)*normT .product20 u)=_
  rw [centered_normQ _ _ hu,normX_eq,normS_eq,centered_normT _ _ hu,centered_normH _ _ hu]
  unfold genSeamU genSeamW centeredB_Ucoeff centeredB_Wcoeff eplusPoly S_poly
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Fin.isValue,map_add,map_mul]
  ring

lemma centered_B_M_coeff0 (u:Fin 25→ℝ) (hu:u 0=0) : (nb u 6).coeff 0=0 := by
  rw [centered_B_fifth_identity u hu]
  simp [M_B_poly,centeredBPsi,centeredBL,eplusPoly,T_drop,H_drop,Q_poly,S_poly,coeff_zero_eq_eval_zero]
lemma genSeamM_coeff0 (p:PrefixParams) (ρ s x τ:ℝ) (v:Fin 3→ℝ) : (genSeamM p ρ s x τ v).coeff 0=0 := by
  simp [genSeamM,M_B_seam_poly,genSeamL,eplusPoly,T_drop,H_drop,Q_poly,S_poly,polyOf3,coeff_zero_eq_eval_zero]

/-- Once the actual finite fifth differs by an old-space correction, the actual
sixth and the full final space are exactly the corrected seam program. All nine
last coefficients remain genuine (the five U coordinates absorb the constant-free correction). -/
theorem centered_B_finite_to_seam (a:Fin 25→ℝ) (ha:a 0=0) (p:PrefixParams) (hp:centeredPrefixOfNorm a=p)
    (ρ s x τ:ℝ) (v:Fin 3→ℝ) (hM:nb a 6-genSeamM p ρ s x τ v∈V_sub p) :
    ∃ u:Fin 5→ℝ,∃ w:Fin 4→ℝ,normProj25 .product20 a=genSeamProj p ρ s x τ v u w := by
  let U := genSeamU p (centeredB_Ucoeff a)+(nb a 6-genSeamM p ρ s x τ v)
  have hU : U∈V_sub p := Submodule.add_mem _ (VPlus_le_V p (genSeamU_memPlus _ _)) hM
  have hU0 : U.coeff 0=0 := by
    unfold U
    rw [coeff_add,coeff_sub,genSeamU_coeff0,centered_B_M_coeff0 a ha,genSeamM_coeff0]
    norm_num
  obtain ⟨u,hu⟩ := genSeamU_surj p (centered_V_const0_memPlus p hU hU0)
  let w := centeredB_Wcoeff a
  let G := genSeamBasis p ρ s x τ v u w
  let N := normBasis25 .product20 a
  let W := Submodule.span ℝ (Set.range G)
  let V := Submodule.span ℝ (Set.range N)
  have hspan : firstBasisSpan8 N 6=firstBasisSpan8 G 6 := by
    rw [←normVecPrefix6_eq,genSeam_prefixSpan]
    unfold normVecPrefix6
    rw [centered_normPrefix_eq _ _ ha,hp]
  have hGprefix : firstBasisSpan8 G 6≤W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩; exact Submodule.subset_span ⟨i,rfl⟩
  have hNprefix : firstBasisSpan8 N 6≤V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩; exact Submodule.subset_span ⟨i,rfl⟩
  let q := nb a 6-genSeamM p ρ s x τ v
  have hqW : polyToE32 q∈W := hGprefix (by rw [genSeam_prefixSpan]; exact ⟨q,hM,rfl⟩)
  have hqV : polyToE32 q∈V := hNprefix (by rw [hspan,genSeam_prefixSpan]; exact ⟨q,hM,rfl⟩)
  have h6 : N 6=G 6+polyToE32 q := by
    change polyToE32 (nb a 6)=polyToE32 (genSeamM p ρ s x τ v)+polyToE32 q
    rw [←map_add]
    congr 1
    dsimp only [q]
    abel
  have h7 : N 7=G 7 := by
    change polyToE32 (nb a 7)=polyToE32 (genSeamZ p ρ s x τ v u w)
    congr 1
    rw [centered_B_literal_Z a ha,hp,genSeamZ,hu]
    dsimp only [U,w]
    ring
  have he : V=W := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      by_cases hi:i.val<6
      · exact hGprefix (hspan ▸ (show N i∈firstBasisSpan8 N 6 from Submodule.subset_span ⟨i,hi,rfl⟩))
      by_cases h:i=6
      · subst i; rw [h6]; exact Submodule.add_mem _ (Submodule.subset_span ⟨6,rfl⟩) hqW
      have h':i=7 := Fin.ext (by omega)
      subst i; rw [h7]; exact Submodule.subset_span ⟨7,rfl⟩
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      by_cases hi:i.val<6
      · exact hNprefix (hspan.symm ▸ (show G i∈firstBasisSpan8 G 6 from Submodule.subset_span ⟨i,hi,rfl⟩))
      by_cases h:i=6
      · subst i
        have hEq : G 6=N 6-polyToE32 q := by rw [h6]; abel
        rw [hEq]; exact Submodule.sub_mem _ (Submodule.subset_span ⟨6,rfl⟩) hqV
      have h':i=7 := Fin.ext (by omega)
      subst i; rw [←h7]; exact Submodule.subset_span ⟨7,rfl⟩
  refine ⟨u,w,?_⟩
  change projOfFrame (gramSchmidt8 N)=projOfFrame (gramSchmidt8 G)
  rw [←projOfSubspace8_eq_of_basis (linearIndependent_normBasis25 .product20 a) rfl,
    ←projOfSubspace8_eq_of_basis (genSeamBasis_independent p ρ s x τ v u w) rfl]
  exact congrArg projOfSubspace8 he

#print axioms centered_B_literal_Z
#print axioms centered_B_finite_to_seam
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart5

-- Source BGeneralFinitePack
section PhysicalPart6
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Polynomial Set Matrix Filter Topology
noncomputable section
set_option maxHeartbeats 600000

/-- Original finite relative coordinates (p,ρ,c,s,x,K,U,W), including c=0.
Literal gate parameters are obtained by the already verified prefix inverse,
the true affine L(K), and the old-span corrections in the sixth gate. -/
def finiteNormParams (p : PrefixParams) (ρ c s x : ℝ) (k : Fin 3→ℝ)
    (u : Fin 5→ℝ) (w : Fin 4→ℝ) : Fin 25→ℝ :=
  let b := genBPrefix p
  let l := genSeamLcoords p 1 k
  fun i => match i.val with
    | 9 => l 2
    | 10 => l 1
    | 11 => l 0
    | 12 => x+c*p.eps
    | 13 => s+c*p.delta-centeredT2 b
    | 14 => c-centeredT4 b
    | 15 => ρ-centeredT8 b
    | 16 => w 0
    | 17 => w 1-centeredT2 b
    | 18 => w 2-centeredT4 b
    | 19 => w 3-centeredT8 b
    | 20 => u 0
    | 21 => u 1-u 4*centeredT2 b
    | 22 => u 2-u 4*centeredT4 b
    | 23 => u 3-u 4*centeredT8 b
    | 24 => u 4
    | _ => b i

theorem finiteNormParams_exact (p : PrefixParams) (hD : p.D0_drop≠0)
    (ρ c s x : ℝ) (k : Fin 3→ℝ) (u : Fin 5→ℝ) (w : Fin 4→ℝ) :
    let b := finiteNormParams p ρ c s x k u w
    b 0=0 ∧ centeredPrefixOfNorm b=p ∧ centeredBRho b=ρ ∧
      centeredBL b=genSeamL p 1 k ∧
      centeredBPsi b=C c*L0_drop p+eplusPoly 0 s x ∧
      centeredB_Ucoeff b=u ∧ centeredB_Wcoeff b=w := by
  intro b
  have hprefix : centeredPrefixOfNorm b=centeredPrefixOfNorm (genBPrefix p) := by
    rfl
  have ht8 : centeredT8 b=centeredT8 (genBPrefix p) := rfl
  have ht4 : centeredT4 b=centeredT4 (genBPrefix p) := rfl
  have ht2 : centeredT2 b=centeredT2 (genBPrefix p) := rfl
  have h0 : b 0=0 := rfl
  have hρ : centeredBRho b=ρ := by
    unfold centeredBRho
    rw [ht8]
    change centeredT8 (genBPrefix p)+(ρ-centeredT8 (genBPrefix p))=ρ
    ring
  have hL : centeredBL b=genSeamL p 1 k := rfl
  have hψ : centeredBPsi b=C c*L0_drop p+eplusPoly 0 s x := by
    unfold centeredBPsi
    rw [ht4,ht2]
    change eplusPoly (centeredT4 (genBPrefix p)+(c-centeredT4 (genBPrefix p)))
      (centeredT2 (genBPrefix p)+(s+c*p.delta-centeredT2 (genBPrefix p))) (x+c*p.eps)=_
    unfold eplusPoly L0_drop
    simp only [map_add,map_sub,map_mul,map_zero,zero_mul,zero_add]
    ring
  have hU : centeredB_Ucoeff b=u := by
    ext i
    fin_cases i
    · rfl
    · change u 1-u 4*centeredT2 (genBPrefix p)+u 4*centeredT2 b=u 1
      rw [ht2]; ring
    · change u 2-u 4*centeredT4 (genBPrefix p)+u 4*centeredT4 b=u 2
      rw [ht4]; ring
    · change u 3-u 4*centeredT8 (genBPrefix p)+u 4*centeredT8 b=u 3
      rw [ht8]; ring
    · rfl
  have hW : centeredB_Wcoeff b=w := by
    ext i
    fin_cases i
    · rfl
    · change w 1-centeredT2 (genBPrefix p)+centeredT2 b=w 1
      rw [ht2]; ring
    · change w 2-centeredT4 (genBPrefix p)+centeredT4 b=w 2
      rw [ht4]; ring
    · change w 3-centeredT8 (genBPrefix p)+centeredT8 b=w 3
      rw [ht8]; ring
  exact ⟨h0,hprefix.trans (genBPrefix_inverse p hD),hρ,hL,hψ,hU,hW⟩

#print axioms finiteNormParams_exact
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart6

-- Source BGeneralSeamLowReadout
section PhysicalPart7
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Polynomial Set
noncomputable section
set_option maxHeartbeats 500000

def genSeamLRead (p : PrefixParams) (P : ℝ[X]) : Fin 3→ℝ :=
  genSeamHighLprime p P-genSeamRhoRead p P • ![1,p.h-p.delta,p.B-p.eps]
def genSeamLpolyRead (p : PrefixParams) (P : ℝ[X]) : ℝ[X] :=
  let l:=genSeamLRead p P
  eplusPoly (l 0) (l 1) (l 2)
def genSeamTailRead (p : PrefixParams) (P : ℝ[X]) : ℝ[X] :=
  let R := P-(T_drop p+C (genSeamRhoRead p P)*H_drop p)*(H_drop p+genSeamLpolyRead p P)
  R-C (R.coeff 12)*T_drop p
def genSeamSRead (p : PrefixParams) (P : ℝ[X]) : ℝ := (genSeamTailRead p P).coeff 10
def genSeamXRead (p : PrefixParams) (P : ℝ[X]) : ℝ := (genSeamTailRead p P).coeff 9
def genSeamVRead (p : PrefixParams) (P : ℝ[X]) : Fin 3→ℝ :=
  pi8653 p (genSeamTailRead p P-eplusPoly 0 (genSeamSRead p P) (genSeamXRead p P)*(H_drop p+genSeamLpolyRead p P))

theorem genSeamFullFifthReadout (p : PrefixParams) (hD : p.D0_drop≠0)
    (ρ s x τ : ℝ) (v : Fin 3→ℝ) (q : ℝ[X]) (hq : q∈V_sub p) :
    let P := genSeamM p ρ s x τ v+q
    genSeamRhoRead p P=ρ ∧ genSeamLRead p P=genSeamLcoords p τ v ∧
      genSeamSRead p P=s ∧ genSeamXRead p P=x ∧ genSeamVRead p P=v := by
  intro P
  obtain ⟨hLP,hρ⟩ := genSeamHigh_readout p hD ρ s x τ v q hq
  have hL : genSeamLRead p P=genSeamLcoords p τ v := by unfold genSeamLRead; rw [hLP,hρ,add_sub_cancel_right]
  have hLpoly : genSeamLpolyRead p P=genSeamL p τ v := by unfold genSeamLpolyRead genSeamL; rw [hL]
  let F := eplusPoly 0 s x*(H_drop p+genSeamL p τ v)
  let R := P-(T_drop p+C ρ*H_drop p)*(H_drop p+genSeamL p τ v)
  let q' := q-C (q.coeff 12)*T_drop p
  have hR : R=F+polyOf3 v+q := by
    unfold R P genSeamM M_B_seam_poly F; ring
  have hTmem : T_drop p∈V_sub p := Submodule.subset_span ⟨5,rfl⟩
  have hq'mem : q'∈V_sub p := by
    unfold q'
    rw [←smul_eq_C_mul]
    exact Submodule.sub_mem _ hq (Submodule.smul_mem _ _ hTmem)
  have hq'12 : q'.coeff 12=0 := by unfold q'; rw [coeff_sub,coeff_C_mul,coeff_T_12,mul_one,sub_self]
  have hq'prop := (mem_V_sub_props p hq'mem).2.2 hq'12
  have hFcap : HasCap 10 F := by
    have hψ : HasCap 2 (eplusPoly 0 s x) := by
      unfold eplusPoly
      simp only [map_zero,zero_mul,zero_add]
      exact hasCap_add (hasCap_C_mul _ hasCap_S) (hasCap_mono (by decide) (hasCap_C_mul _ hasCap_X))
    exact hasCap_mul hψ (hasCap_add (hasCap_H p) (hasCap_mono (by decide) (hasCap_eplus _ _ _)))
  have hR12 : R.coeff 12=q.coeff 12 := by rw [hR,coeff_add,coeff_add,hFcap 12 (by decide),hasCap_polyOf3 v 12 (by decide),zero_add,zero_add]
  have htail : genSeamTailRead p P=F+polyOf3 v+q' := by
    unfold genSeamTailRead
    rw [hρ,hLpoly]
    change R-C (R.coeff 12)*T_drop p=_
    rw [hR12,hR]
    unfold q'; ring
  have hF10 : F.coeff 10=s := by
    have he : F=C s*(H_drop p*X^2)+C x*(H_drop p*X)+eplusPoly 0 s x*genSeamL p τ v := by unfold F eplusPoly Q_poly S_poly; simp only [map_zero,zero_mul,zero_add]; ring
    rw [he,coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,coeff_mul_X_pow',coeff_mul_X,
      show (eplusPoly 0 s x*genSeamL p τ v).coeff 10=0 from hasCap_mul (hasCap_eplus _ _ _) (hasCap_eplus _ _ _) 10 (by decide),
      coeff_H_8,hasCap_H p 9 (by decide)]
    norm_num
  have hF9 : F.coeff 9=x := by
    have he : F=C s*(H_drop p*X^2)+C x*(H_drop p*X)+eplusPoly 0 s x*genSeamL p τ v := by unfold F eplusPoly Q_poly S_poly; simp only [map_zero,zero_mul,zero_add]; ring
    rw [he,coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,coeff_mul_X_pow',coeff_mul_X,
      show (eplusPoly 0 s x*genSeamL p τ v).coeff 9=0 from hasCap_mul (hasCap_eplus _ _ _) (hasCap_eplus _ _ _) 9 (by decide),
      coeff_H_7,coeff_H_8]
    norm_num
  have hs : genSeamSRead p P=s := by unfold genSeamSRead; rw [htail,coeff_add,coeff_add,hF10,hasCap_polyOf3 v 10 (by decide),hq'prop.1]; ring
  have hx : genSeamXRead p P=x := by unfold genSeamXRead; rw [htail,coeff_add,coeff_add,hF9,hasCap_polyOf3 v 9 (by decide),hq'prop.2.1]; ring
  refine ⟨hρ,hL,hs,hx,?_⟩
  unfold genSeamVRead
  rw [htail,hs,hx,hLpoly]
  change pi8653 p (F+polyOf3 v+q'-F)=v
  have he : F+polyOf3 v+q'-F=polyOf3 v+q' := by abel
  rw [he,map_add,pi8653_polyOf3,hq'prop.2.2.2,add_zero]

def genSeamTauRead (p : PrefixParams) (P : ℝ[X]) : ℝ :=
  let v := genSeamVRead p P
  let k := K_drop p (genSeamLpolyRead p P)
  (∑ j : Fin 3, k j*v j)/(∑ j : Fin 3,v j^2)

theorem genSeamTau_readout (p : PrefixParams) (hD : p.D0_drop≠0)
    (ρ s x τ : ℝ) (v : Fin 3→ℝ) (hv : v≠0) (q : ℝ[X]) (hq : q∈V_sub p) :
    genSeamTauRead p (genSeamM p ρ s x τ v+q)=τ := by
  let P := genSeamM p ρ s x τ v+q
  obtain ⟨_,hL,_,_,hV⟩ := genSeamFullFifthReadout p hD ρ s x τ v q hq
  have hLp : genSeamLpolyRead p P=genSeamL p τ v := by unfold genSeamLpolyRead genSeamL; rw [hL]
  have hpos : 0<∑ j : Fin 3,v j^2 := by
    obtain ⟨j,hj⟩ : ∃ j,v j≠0 := by
      by_contra hn; push Not at hn; exact hv (funext hn)
    exact Finset.sum_pos' (fun _ _=>sq_nonneg _) ⟨j,Finset.mem_univ _,sq_pos_of_ne_zero hj⟩
  unfold genSeamTauRead
  rw [hV,hLp,genSeamK p hD]
  change (∑ j : Fin 3,(τ*v j)*v j)/(∑ j : Fin 3,v j^2)=τ
  have hs : ∑ j : Fin 3,(τ*v j)*v j=τ*(∑ j : Fin 3,v j^2) := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
  rw [hs,mul_div_cancel_right₀ _ hpos.ne']

#print axioms genSeamFullFifthReadout
#print axioms genSeamTau_readout
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart7
