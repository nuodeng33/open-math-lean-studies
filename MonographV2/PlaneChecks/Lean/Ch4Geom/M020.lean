module
public import Ch4Geom.M018
public import Ch4Geom.M019
public import DropUnion.AFiniteFactor

-- Source DropUnion.ActualEscapeSubsequence
section PhysicalPart1
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section

theorem unbounded_coordinate_subseq {r:ℕ} (x:ℕ→Fin r→ℝ)
    (hx:Tendsto (fun n=>‖x n‖) atTop atTop) :
    ∃ v:Fin r→ℝ,‖v‖=1 ∧ ∃ φ:ℕ→ℕ,StrictMono φ ∧
      Tendsto (fun n=>‖x (φ n)‖⁻¹ • x (φ n)) atTop (𝓝 v) := by
  let z := fun n=>‖x n‖⁻¹ • x n
  have hs: ∀ᶠ n in atTop,z n∈Metric.sphere 0 1 := by
    filter_upwards [(tendsto_atTop.1 hx 1)] with n hn
    rw [Metric.mem_sphere,dist_zero_right]
    dsimp [z]
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (by linarith)]
  obtain ⟨v,hv,φ,hφ,ht⟩ := (isCompact_sphere (0:Fin r→ℝ) 1).tendsto_subseq' hs.frequently
  exact ⟨v,by simpa [Metric.mem_sphere,dist_zero_right] using hv,φ,hφ,ht⟩

def aSquareFullFrame (p:PrefixParams) : Fin 5→E32 :=
  ![polyToE32 (T_drop p),polyToE32 (H_drop p),polyToE32 Q_poly,polyToE32 S_poly,polyToE32 X]
def cSquareFullFrame (p:PrefixParams) : Fin 4→E32 :=
  ![polyToE32 (H_drop p),polyToE32 Q_poly,polyToE32 S_poly,polyToE32 X]

theorem continuous_aSquareFullFrame : Continuous (fun z:Fin 8→ℝ=>aSquareFullFrame (prefixCoords z)) := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_centeredTVec
  · exact continuous_centeredHVec
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
theorem continuous_cSquareFullFrame : Continuous (fun z:Fin 8→ℝ=>cSquareFullFrame (prefixCoords z)) := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_centeredHVec
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const

lemma aSquareFullFrame_eq (p:PrefixParams) (x:Fin 5→ℝ) :
    edgeCompVec (aSquareFullFrame p) x=polyToE32 (aN p (x 0) (x 1) (eplusPoly (x 2) (x 3) (x 4))) := by
  unfold edgeCompVec aSquareFullFrame aN eplusPoly
  simp [Fin.sum_univ_succ,←poly_smul,map_add,add_assoc]

lemma cSquareFullFrame_eq (p:PrefixParams) (x:Fin 4→ℝ) :
    edgeCompVec (cSquareFullFrame p) x=polyToE32 (lowN p (x 0) (eplusPoly (x 1) (x 2) (x 3))) := by
  unfold edgeCompVec cSquareFullFrame lowN eplusPoly
  simp [Fin.sum_univ_succ,←poly_smul,map_add,add_assoc]

lemma edgeCompVec_smul {r:ℕ} (B:Fin r→E32) (t:ℝ) (x:Fin r→ℝ) :
    edgeCompVec B (t • x)=t • edgeCompVec B x := by
  unfold edgeCompVec
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Pi.smul_apply,smul_smul]
  rfl

/-- Any unbounded actual A square sequence with convergent true recovered base and
quotient has a subsequence in one of the two projective axis directions. This
discharges the existence of the normalized nonzero limiting direction. -/
theorem aActualEscape_subseq {z:ℕ→Fin 8→ℝ} {z0:Fin 8→ℝ} (hz:Tendsto z atTop (𝓝 z0))
    (hD:(prefixCoords z0).D0_drop≠0) (hχ:2*(prefixCoords z0).chi≠(prefixCoords z0).h*(prefixCoords z0).B)
    (a b ω pQ pS pX:ℝ)
    {G:ℕ→Fin 7→E32} {G0:Fin 7→E32} (hG:LinearIndependent ℝ G0) (hGT:Tendsto G atTop (𝓝 G0))
    (hU:Submodule.span ℝ (Set.range G0)=Submodule.map polyToE32 (aOld (prefixCoords z0) a b ω (eplusPoly pQ pS pX)))
    (x:ℕ→Fin 5→ℝ) (hx:Tendsto (fun n=>‖x n‖) atTop atTop)
    {Y0:E32}
    (hY:Tendsto (fun n=>gramAnn (G n)
      (vecProd32 (edgeCompVec (aSquareFullFrame (prefixCoords (z n))) (x n))
        (edgeCompVec (aSquareFullFrame (prefixCoords (z n))) (x n)))) atTop (𝓝 Y0)) :
    ∃ v:Fin 5→ℝ,‖v‖=1 ∧ v 0=0 ∧ v 1=0 ∧ v 2=0 ∧ v 3*v 4=0 ∧
      ∃ φ:ℕ→ℕ,StrictMono φ ∧ Tendsto (fun n=>‖x (φ n)‖⁻¹ • x (φ n)) atTop (𝓝 v) := by
  obtain ⟨v,hv,φ,hφ,hvlim⟩ := unbounded_coordinate_subseq x hx
  have hφT := hφ.tendsto_atTop
  have hscale := tendsto_inv_atTop_zero.comp (hx.comp hφT)
  have hB := continuous_aSquareFullFrame.continuousAt.tendsto.comp (hz.comp hφT)
  have hN := edgeCompVec_continuous.continuousAt.tendsto.comp (hB.prodMk_nhds hvlim)
  have hN' : Tendsto (fun n=>‖x (φ n)‖⁻¹ • edgeCompVec (aSquareFullFrame (prefixCoords (z (φ n)))) (x (φ n))) atTop
      (𝓝 (polyToE32 (aN (prefixCoords z0) (v 0) (v 1) (eplusPoly (v 2) (v 3) (v 4))))) := by
    change Tendsto (fun n=>edgeCompVec (aSquareFullFrame (prefixCoords (z (φ n)))) (‖x (φ n)‖⁻¹ • x (φ n))) atTop
      (𝓝 (edgeCompVec (aSquareFullFrame (prefixCoords z0)) v)) at hN
    rw [aSquareFullFrame_eq] at hN
    simpa only [edgeCompVec_smul] using hN
  obtain ⟨h0,h1,h2,h3⟩ := aActualProjectiveDirection hD hχ a b ω pQ pS pX
    (v 0) (v 1) (v 2) (v 3) (v 4) hG (hGT.comp hφT) hU hscale hN' (hY.comp hφT)
  exact ⟨v,hv,h0,h1,h2,h3,φ,hφ,hvlim⟩

/-- Corresponding actual C axis subsequence, with no projective-subsequence premise. -/
theorem cActualEscape_subseq {z:ℕ→Fin 8→ℝ} {z0:Fin 8→ℝ} (hz:Tendsto z atTop (𝓝 z0))
    (hχ:2*(prefixCoords z0).chi≠(prefixCoords z0).h*(prefixCoords z0).B)
    {G:ℕ→Fin 6→E32} {G0:Fin 6→E32} (hG:LinearIndependent ℝ G0) (hGT:Tendsto G atTop (𝓝 G0))
    (hU:Submodule.span ℝ (Set.range G0)=Submodule.map polyToE32 (V_sub (prefixCoords z0)))
    (x:ℕ→Fin 4→ℝ) (hx:Tendsto (fun n=>‖x n‖) atTop atTop)
    {Y0:E32}
    (hY:Tendsto (fun n=>gramAnn (G n)
      (vecProd32 (edgeCompVec (cSquareFullFrame (prefixCoords (z n))) (x n))
        (edgeCompVec (cSquareFullFrame (prefixCoords (z n))) (x n)))) atTop (𝓝 Y0)) :
    ∃ v:Fin 4→ℝ,‖v‖=1 ∧ v 0=0 ∧ v 1=0 ∧ v 2*v 3=0 ∧
      ∃ φ:ℕ→ℕ,StrictMono φ ∧ Tendsto (fun n=>‖x (φ n)‖⁻¹ • x (φ n)) atTop (𝓝 v) := by
  obtain ⟨v,hv,φ,hφ,hvlim⟩ := unbounded_coordinate_subseq x hx
  have hφT := hφ.tendsto_atTop
  have hscale := tendsto_inv_atTop_zero.comp (hx.comp hφT)
  have hB := continuous_cSquareFullFrame.continuousAt.tendsto.comp (hz.comp hφT)
  have hN := edgeCompVec_continuous.continuousAt.tendsto.comp (hB.prodMk_nhds hvlim)
  have hN' : Tendsto (fun n=>‖x (φ n)‖⁻¹ • edgeCompVec (cSquareFullFrame (prefixCoords (z (φ n)))) (x (φ n))) atTop
      (𝓝 (polyToE32 (lowN (prefixCoords z0) (v 0) (eplusPoly (v 1) (v 2) (v 3))))) := by
    change Tendsto (fun n=>edgeCompVec (cSquareFullFrame (prefixCoords (z (φ n)))) (‖x (φ n)‖⁻¹ • x (φ n))) atTop
      (𝓝 (edgeCompVec (cSquareFullFrame (prefixCoords z0)) v)) at hN
    rw [cSquareFullFrame_eq] at hN
    simpa only [edgeCompVec_smul] using hN
  obtain ⟨h0,h1,h2⟩ := cActualProjectiveDirection hχ
    (v 0) (v 1) (v 2) (v 3) hG (hGT.comp hφT) hU hscale hN' (hY.comp hφT)
  exact ⟨v,hv,h0,h1,h2,φ,hφ,hvlim⟩

#print axioms aActualEscape_subseq
#print axioms cActualEscape_subseq
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart1

-- Source DropUnion.AFifthInverse
section PhysicalPart2
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
open scoped Matrix
noncomputable section

def aReadA (p:PrefixParams) (M:ℝ[X]) : ℝ := M.coeff 14-p.d0
def aReadB (p:PrefixParams) (M:ℝ[X]) : ℝ := M.coeff 13-p.f
def aReadResidual (p:PrefixParams) (M:ℝ[X]) : ℝ[X] :=
  M-T_drop p*monicQuartic (aReadA p M) (aReadB p M)
def aReadOmega (p:PrefixParams) (M:ℝ[X]) : ℝ :=
  ((aReadResidual p M).coeff 10-(aReadResidual p M).coeff 12*p.d0)/(p.h+aReadA p M-p.d0)
def aReadResidual2 (p:PrefixParams) (M:ℝ[X]) : ℝ[X] :=
  aReadResidual p M-C (aReadOmega p M)*(H_drop p*monicQuartic (aReadA p M) (aReadB p M))
def aReadP (p:PrefixParams) (M:ℝ[X]) : Fin 3→ℝ :=
  let R := aReadResidual2 p M
  (J_mat p (aReadA p M) (aReadB p M))⁻¹ *ᵥ
    pi8653 p (R-C (R.coeff 12)*T_drop p)

lemma aT_mul_e_coeff (p:PrefixParams) (a b:ℝ) :
    (T_drop p*monicQuartic a b).coeff 14=p.d0+a ∧
      (T_drop p*monicQuartic a b).coeff 13=p.f+b := by
  have h : T_drop p*monicQuartic a b =
    X^16+C (p.d0+a)*X^14+C (p.f+b)*X^13+C (a*p.d0)*X^12+
      C (b*p.d0+a*p.f+p.g)*X^11+C (b*p.f+p.t6)*X^10+
      C (a*p.g+p.t5)*X^9+C (b*p.g+a*p.t6)*X^8+
      C (b*p.t6+a*p.t5+p.t3)*X^7+C (b*p.t5)*X^6+
      C (a*p.t3)*X^5+C (b*p.t3)*X^4 := by
    unfold T_drop monicQuartic Q_poly S_poly
    simp only [map_add,map_mul]
    ring
  rw [h]
  simp only [coeff_add,coeff_C_mul,coeff_X_pow]
  norm_num

/-- Recover the physical A fifth parameters from any representative modulo first-six
space, without selecting raw gate coordinates or assuming uniqueness of a representative. -/
theorem aFifth_inverse_exact (p:PrefixParams) (a b ω pQ pS pX:ℝ) {M:ℝ[X]}
    (hM:M-M_A_poly p a b ω (eplusPoly pQ pS pX)∈V_sub p)
    (hω:p.h+a-p.d0≠0) (hD:p.D_guard a b≠0) :
    aReadA p M=a ∧ aReadB p M=b ∧ aReadOmega p M=ω ∧
      aReadP p M=![pQ,pS,pX] := by
  let E := eplusPoly pQ pS pX
  let e := monicQuartic a b
  let v := M-M_A_poly p a b ω E
  have hv:v∈V_sub p := hM
  have hvc := (mem_V_sub_props p hv).1
  have hEq : M=T_drop p*e+C ω*(H_drop p*e)+E*e+v := by
    unfold v M_A_poly
    ring
  have hHcap:=hasCap_mul (hasCap_H p) (hasCap_monicQuartic a b)
  have hEcap:=hasCap_mul (hasCap_eplus pQ pS pX) (hasCap_monicQuartic a b)
  have ha : aReadA p M=a := by
    rw [aReadA,hEq,coeff_add,coeff_add,coeff_add,coeff_C_mul,
      hHcap 14 (by decide),hEcap 14 (by decide),hvc 14 (by decide),(aT_mul_e_coeff p a b).1]
    ring
  have hb : aReadB p M=b := by
    rw [aReadB,hEq,coeff_add,coeff_add,coeff_add,coeff_C_mul,
      hHcap 13 (by decide),hEcap 13 (by decide),hvc 13 (by decide),(aT_mul_e_coeff p a b).2]
    ring
  have hR:aReadResidual p M=C ω*(H_drop p*e)+E*e+v := by
    unfold aReadResidual
    rw [ha,hb,hEq]
    ring
  have hv12 : (v-C (v.coeff 12)*T_drop p)∈V_sub p := by
    rw [←poly_smul]
    exact Submodule.sub_mem _ hv (Submodule.smul_mem _ _ (Submodule.subset_span ⟨5,rfl⟩))
  have hv0 : (v-C (v.coeff 12)*T_drop p).coeff 12=0 := by
    rw [coeff_sub,coeff_C_mul,coeff_T_12,mul_one,sub_self]
  obtain ⟨hv10,_,_,hvpi⟩ := (mem_V_sub_props p hv12).2.2 hv0
  have hv10' : v.coeff 10-v.coeff 12*p.d0=0 := by
    simpa [coeff_sub,coeff_C_mul,T_drop,coeff_X_pow] using hv10
  have hH12 : (H_drop p*e).coeff 12=1 := by
    rw [mul_comm]; exact (aQuartic_mul_H_coeff p a b).1
  have hH10 : (H_drop p*e).coeff 10=p.h+a := by
    rw [mul_comm]; exact (aQuartic_mul_H_coeff p a b).2
  have ho : aReadOmega p M=ω := by
    unfold aReadOmega
    rw [ha,hR,coeff_add,coeff_add,coeff_C_mul,hH10,hEcap 10 (by decide),add_zero,
      coeff_add,coeff_add,coeff_C_mul,hH12,hEcap 12 (by decide),mul_one,add_zero]
    apply (div_eq_iff hω).mpr
    nlinarith [hv10']
  have hR2:aReadResidual2 p M=E*e+v := by
    unfold aReadResidual2
    rw [ha,hb,ho,hR]
    ring
  have hR12 : (aReadResidual2 p M).coeff 12=v.coeff 12 := by
    rw [hR2,coeff_add,hEcap 12 (by decide),zero_add]
  have hp : aReadP p M=![pQ,pS,pX] := by
    unfold aReadP
    dsimp only
    rw [ha,hb,hR12,hR2]
    have heq:E*e+v-C (v.coeff 12)*T_drop p = e*E+(v-C (v.coeff 12)*T_drop p) := by ring
    rw [heq,map_add,hvpi,add_zero]
    change (J_mat p a b)⁻¹ *ᵥ pi8653 p (monicQuartic a b*eplusPoly pQ pS pX)=_
    rw [pi8653_mul_eplus,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _
      (isUnit_iff_ne_zero.mpr (by rw [det_J_mat]; exact neg_ne_zero.mpr hD)),Matrix.one_mulVec]
  exact ⟨ha,hb,ho,hp⟩

#print axioms aFifth_inverse_exact
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart2

-- Source DropUnion.AFifthInverseContinuous
section PhysicalPart3
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
open scoped Matrix
noncomputable section
set_option maxRecDepth 4000
set_option maxHeartbeats 1000000
abbrev AReadInput := (Fin 8→ℝ)×E32

def aVecReadA (w:AReadInput) : ℝ := w.2 14-w.1 3
def aVecReadB (w:AReadInput) : ℝ := w.2 13-w.1 4
def aVecE (w:AReadInput) : E32 :=
  polyToE32 Q_poly+aVecReadA w • polyToE32 S_poly+aVecReadB w • polyToE32 X
def aVecR (w:AReadInput) : E32 := w.2-vecProd32 (centeredTVec w.1) (aVecE w)
def aVecReadOmega (w:AReadInput) : ℝ :=
  (aVecR w 10-aVecR w 12*w.1 3)/(w.1 0+aVecReadA w-w.1 3)
def aVecR2 (w:AReadInput) : E32 := aVecR w-aVecReadOmega w • vecProd32 (centeredHVec w.1) (aVecE w)
def aVecR3 (w:AReadInput) : E32 := aVecR2 w-aVecR2 w 12 • centeredTVec w.1
def aVecPi (w:AReadInput) : Fin 3→ℝ :=
  ![aVecR3 w 6-aVecR3 w 8*w.1 0,aVecR3 w 5-aVecR3 w 8*w.1 1,
    aVecR3 w 3-aVecR3 w 8*w.1 2]
def aVecJ (w:AReadInput) : Matrix (Fin 3) (Fin 3) ℝ := J_mat (prefixCoords w.1) (aVecReadA w) (aVecReadB w)
def aVecReadP (w:AReadInput) : Fin 3→ℝ := (aVecJ w)⁻¹ *ᵥ aVecPi w
def aVecReadAll (w:AReadInput) : Fin 6→ℝ :=
  ![aVecReadA w,aVecReadB w,aVecReadOmega w,aVecReadP w 0,aVecReadP w 1,aVecReadP w 2]

lemma aVecReadA_cont : Continuous aVecReadA := by unfold aVecReadA; fun_prop
lemma aVecReadB_cont : Continuous aVecReadB := by unfold aVecReadB; fun_prop
lemma aVecE_cont : Continuous aVecE := by
  unfold aVecE
  exact (continuous_const.add (aVecReadA_cont.smul continuous_const)).add (aVecReadB_cont.smul continuous_const)
lemma aVecR_cont : Continuous aVecR := by
  have hT : Continuous (fun w:AReadInput=>centeredTVec w.1) := continuous_centeredTVec.comp continuous_fst
  have hp : Continuous (fun w:AReadInput=>(centeredTVec w.1,aVecE w)) := hT.prodMk aVecE_cont
  have hv : Continuous (fun w:AReadInput=>vecProd32 (centeredTVec w.1) (aVecE w)) := by
    change Continuous ((fun z:E32×E32=>vecProd32 z.1 z.2) ∘ (fun w:AReadInput=>(centeredTVec w.1,aVecE w)))
    exact continuous_vecProd32.comp hp
  exact continuous_snd.sub hv
lemma aVecReadOmega_contAt (w:AReadInput) (h:w.1 0+aVecReadA w-w.1 3≠0) :
    ContinuousAt aVecReadOmega w := by
  unfold aVecReadOmega
  have hR (i:Fin 33):Continuous (fun z=>aVecR z i) := (continuous_apply i).comp aVecR_cont
  have hz (i:Fin 8):Continuous (fun z:AReadInput=>z.1 i) := (continuous_apply i).comp continuous_fst
  exact ((hR 10).continuousAt.sub ((hR 12).continuousAt.mul (hz 3).continuousAt)).div
    (((hz 0).continuousAt.add aVecReadA_cont.continuousAt).sub (hz 3).continuousAt) h
lemma aVecR2_contAt (w:AReadInput) (h:w.1 0+aVecReadA w-w.1 3≠0) :
    ContinuousAt aVecR2 w := by
  unfold aVecR2
  have hprod:=continuous_vecProd32.comp ((continuous_centeredHVec.comp continuous_fst).prodMk aVecE_cont)
  exact aVecR_cont.continuousAt.sub ((aVecReadOmega_contAt w h).smul hprod.continuousAt)
lemma aVecR3_contAt (w:AReadInput) (h:w.1 0+aVecReadA w-w.1 3≠0) :
    ContinuousAt aVecR3 w := by
  unfold aVecR3
  exact (aVecR2_contAt w h).sub (((continuous_apply 12).continuousAt.comp (aVecR2_contAt w h)).smul
    (continuous_centeredTVec.comp continuous_fst).continuousAt)
lemma aVecPi_contAt (w:AReadInput) (h:w.1 0+aVecReadA w-w.1 3≠0) :
    ContinuousAt aVecPi w := by
  rw [continuousAt_pi]
  intro i
  have hR (j:Fin 33):ContinuousAt (fun z=>aVecR3 z j) w := (continuous_apply j).continuousAt.comp (aVecR3_contAt w h)
  have hz (j:Fin 8):ContinuousAt (fun z:AReadInput=>z.1 j) w := ((continuous_apply j).comp continuous_fst).continuousAt
  fin_cases i
  · exact (hR 6).sub ((hR 8).mul (hz 0))
  · exact (hR 5).sub ((hR 8).mul (hz 1))
  · exact (hR 3).sub ((hR 8).mul (hz 2))
lemma aVecJ_cont : Continuous aVecJ := by
  unfold aVecJ
  apply continuous_matrix
  intro i j
  have hz (i:Fin 8):Continuous (fun w:AReadInput=>w.1 i) := (continuous_apply i).comp continuous_fst
  fin_cases i <;> fin_cases j
  · exact aVecReadA_cont.sub (hz 0)
  · exact continuous_const
  · exact continuous_const
  · exact aVecReadB_cont.sub (hz 1)
  · exact continuous_const
  · exact continuous_const
  · exact (hz 2).neg
  · exact aVecReadB_cont
  · exact aVecReadA_cont

theorem aVecReadAll_contAt (w:AReadInput) (h:w.1 0+aVecReadA w-w.1 3≠0) (hJ:(aVecJ w).det≠0) :
    ContinuousAt aVecReadAll w := by
  have hI : ContinuousAt (fun w=>(aVecJ w)⁻¹) w := by
    apply ContinuousAt.comp (continuousAt_matrix_inv _ ?_) aVecJ_cont.continuousAt
    rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hJ
  have hm : Continuous (fun z:Matrix (Fin 3) (Fin 3) ℝ×(Fin 3→ℝ)=>z.1 *ᵥ z.2) := by
    apply continuous_pi; intro i
    change Continuous (fun z:Matrix (Fin 3) (Fin 3) ℝ×(Fin 3→ℝ)=>∑ j:Fin 3,z.1 i j*z.2 j)
    exact continuous_finsetSum _ (fun j _=>((continuous_apply j).comp ((continuous_apply i).comp
      (continuous_fst : Continuous (Prod.fst : Matrix (Fin 3) (Fin 3) ℝ×(Fin 3→ℝ)→Matrix (Fin 3) (Fin 3) ℝ)))).mul
      ((continuous_apply j).comp continuous_snd))
  have hP : ContinuousAt aVecReadP w := hm.continuousAt.comp (hI.prodMk (aVecPi_contAt w h))
  rw [continuousAt_pi]
  intro i
  fin_cases i
  · exact aVecReadA_cont.continuousAt
  · exact aVecReadB_cont.continuousAt
  · exact aVecReadOmega_contAt w h
  · exact (continuous_apply 0).continuousAt.comp hP
  · exact (continuous_apply 1).continuousAt.comp hP
  · exact (continuous_apply 2).continuousAt.comp hP

lemma aVecE_poly (z:Fin 8→ℝ) (M:ℝ[X]) :
    aVecE (z,polyToE32 M)=polyToE32 (monicQuartic (aReadA (prefixCoords z) M) (aReadB (prefixCoords z) M)) := by
  unfold aVecE monicQuartic
  rw [map_add,map_add,←poly_smul,←poly_smul,map_smul,map_smul]
  rfl
lemma aVecR_poly (z:Fin 8→ℝ) (M:ℝ[X]) :
    aVecR (z,polyToE32 M)=polyToE32 (aReadResidual (prefixCoords z) M) := by
  unfold aVecR aReadResidual
  rw [aVecE_poly,centeredTVec,vecProd32_poly _ _ (hasCap_mono (by decide) (hasCap_T _))
    (hasCap_mono (by decide) (hasCap_monicQuartic _ _)),map_sub]
lemma aVecReadOmega_poly (z:Fin 8→ℝ) (M:ℝ[X]) :
    aVecReadOmega (z,polyToE32 M)=aReadOmega (prefixCoords z) M := by
  unfold aVecReadOmega aReadOmega
  rw [aVecR_poly]
  rfl
lemma aVecR2_poly (z:Fin 8→ℝ) (M:ℝ[X]) :
    aVecR2 (z,polyToE32 M)=polyToE32 (aReadResidual2 (prefixCoords z) M) := by
  unfold aVecR2 aReadResidual2
  rw [aVecR_poly,aVecReadOmega_poly,aVecE_poly,centeredHVec,vecProd32_poly _ _
    (hasCap_mono (by decide) (hasCap_H _)) (hasCap_mono (by decide) (hasCap_monicQuartic _ _)),
    map_sub,←poly_smul,map_smul]
lemma aVecR3_poly (z:Fin 8→ℝ) (M:ℝ[X]) :
    aVecR3 (z,polyToE32 M)=polyToE32 (aReadResidual2 (prefixCoords z) M-
      C ((aReadResidual2 (prefixCoords z) M).coeff 12)*T_drop (prefixCoords z)) := by
  unfold aVecR3
  rw [aVecR2_poly,centeredTVec,map_sub,←poly_smul,map_smul]
  rfl

lemma aVecReadP_poly (z:Fin 8→ℝ) (M:ℝ[X]) :
    aVecReadP (z,polyToE32 M)=aReadP (prefixCoords z) M := by
  unfold aVecReadP aReadP aVecJ aVecPi
  dsimp only
  rw [aVecR3_poly]
  congr 1
  ext i
  fin_cases i <;> simp [pi8653_apply,prefixCoords,H_drop,coeff_X_pow,coeff_C_mul,polyToE32]
  
theorem aVecReadAll_exact (z:Fin 8→ℝ) (M:ℝ[X])
    (a b ω pQ pS pX:ℝ)
    (hM:M-M_A_poly (prefixCoords z) a b ω (eplusPoly pQ pS pX)∈V_sub (prefixCoords z))
    (hω:(prefixCoords z).h+a-(prefixCoords z).d0≠0) (hD:(prefixCoords z).D_guard a b≠0) :
    aVecReadAll (z,polyToE32 M)=![a,b,ω,pQ,pS,pX] := by
  obtain ⟨ha,hb,ho,hp⟩:=aFifth_inverse_exact _ a b ω pQ pS pX hM hω hD
  have ha' : aVecReadA (z,polyToE32 M)=a := ha
  have hb' : aVecReadB (z,polyToE32 M)=b := hb
  unfold aVecReadAll
  rw [ha',hb',aVecReadOmega_poly,aVecReadP_poly,ho,hp]
  rfl

#print axioms aVecReadAll_contAt
#print axioms aVecReadAll_exact
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart3

-- Source DropUnion.AActualFifthShift
section PhysicalPart4
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

def aShiftA (u:Fin 25→ℝ) := u 10-6*bCenter u^2
def aShiftB (u:Fin 25→ℝ) := u 9+2*u 10*bCenter u-8*bCenter u^3
def aShiftL0 (u:Fin 25→ℝ) := u 9*bCenter u+u 10*bCenter u^2-3*bCenter u^4
def aShiftOmega (u:Fin 25→ℝ) := bCenterT8 u+u 14
def aShiftPQ (u:Fin 25→ℝ) := bCenterT4 u+u 13+u 14*bCenteredH4 u
def aShiftPS (u:Fin 25→ℝ) := bCenterT2 u+u 12-6*u 13*bCenter u^2+u 14*bCenteredH2 u
def aShiftPX (u:Fin 25→ℝ) := bCenterT1 u+u 11+2*u 12*bCenter u-8*u 13*bCenter u^3+u 14*bCenteredH1 u
def aShiftR0 (u:Fin 25→ℝ) := bCenterT0 u+u 11*bCenter u+u 12*bCenter u^2-3*u 13*bCenter u^4+u 14*bCenteredH0 u
def aShiftP (u:Fin 25→ℝ) := eplusPoly (aShiftPQ u) (aShiftPS u) (aShiftPX u)

theorem aShiftFifth_formula (u:Fin 25→ℝ) :
    (normPolyBasis25 .square16 u 6).comp (X+C (bCenter u)) =
      (monicQuartic (aShiftA u) (aShiftB u)+C (aShiftL0 u))*
      (T_drop (bCenteredPrefix u)+C (aShiftOmega u)*H_drop (bCenteredPrefix u)+aShiftP u+C (aShiftR0 u)) := by
  change ((nb u 3+C (u 9)*X+C (u 10)*(X*X))*
    (nb u 5+C (u 11)*X+C (u 12)*(X*X)+C (u 13)*nb u 3+C (u 14)*nb u 4)).comp (X+C (bCenter u)) = _
  simp only [mul_comp,add_comp,C_comp,X_comp]
  rw [bCenter_quartic,bCenter_dodecic,bCenter_octic]
  unfold monicQuartic aShiftA aShiftB aShiftL0 aShiftOmega aShiftP aShiftPQ aShiftPS aShiftPX aShiftR0 eplusPoly S_poly
  simp only [map_add,map_sub,map_mul,map_pow,map_ofNat]
  ring

theorem aShiftFifth_mod_V (u:Fin 25→ℝ) :
    (normPolyBasis25 .square16 u 6).comp (X+C (bCenter u)) -
      M_A_poly (bCenteredPrefix u) (aShiftA u) (aShiftB u) (aShiftOmega u) (aShiftP u)∈V_sub (bCenteredPrefix u) := by
  let p:=bCenteredPrefix u
  let e:=monicQuartic (aShiftA u) (aShiftB u)
  let R:=T_drop p+C (aShiftOmega u)*H_drop p+aShiftP u
  have he:e∈V_sub p := aEPlus_le_V _ (ePlus_monicQuartic _ _)
  have hR:R∈V_sub p := by
    unfold R
    rw [←poly_smul]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.subset_span ⟨5,rfl⟩)
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨4,rfl⟩))) (aEPlus_le_V _
        ((mem_EPlus_iff _).mpr ⟨_,_,_,rfl⟩))
  rw [aShiftFifth_formula]
  have heq : (e+C (aShiftL0 u))*(R+C (aShiftR0 u))-M_A_poly p (aShiftA u) (aShiftB u) (aShiftOmega u) (aShiftP u) =
    C (aShiftR0 u)*e+C (aShiftL0 u)*R+C (aShiftL0 u*aShiftR0 u) := by
      unfold M_A_poly R e
      rw [map_mul]
      ring
  change (e+C (aShiftL0 u))*(R+C (aShiftR0 u))-M_A_poly p (aShiftA u) (aShiftB u) (aShiftOmega u) (aShiftP u)∈V_sub p
  rw [heq,←poly_smul,←poly_smul]
  have h1 : (1:ℝ[X])∈V_sub p := Submodule.subset_span ⟨0,rfl⟩
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ he)
    (Submodule.smul_mem _ _ hR)) (prefix_const_mem _ h1 _)

/-- The real degree-16 physical fifth vector differs from its canonical A projector
representative by the true lower prefix, not an artificial normalization. -/
lemma aFifth_canonical_lower_diff (u:Fin 25→ℝ) :
    normPolyBasis25 .square16 u 6-
      vecPoly32 (acCanonicalBasis .square16 (normProj25 .square16 u) 6)∈normPrefixSpan .product20 u 6 := by
  let s:=Rank32.Shape.square16
  let P:=normProj25 s u
  let G:=normBasis25 s u
  let B:=acCanonicalBasis s P
  have hd:=actual_norm_pivot_det s u
  have hrecon:=pivotReadBasis8_reconstruct (shapePiv8 s) (normProj25_frame_fixes s u).1 hd
      ((normProj25_frame_fixes s u).2 6)
  change G 6=∑ j:Fin 8,G 6 (shapePiv8 s j) • B j at hrecon
  have hdiag:G 6 (shapePiv8 s 6)=1 := (normPolyBasis25_triangular s u 6).2
  rw [←Finset.sum_erase_add _ _ (Finset.mem_univ (6:Fin 8)),hdiag,one_smul] at hrecon
  have hm:G 6-B 6∈firstBasisSpan8 G 6 := by
    rw [actual_common_prefix_recovery s s u (by decide) hd,hrecon,add_sub_cancel_right]
    apply Submodule.sum_mem
    intro i hi
    by_cases hlt:i.val<6
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,hlt,rfl⟩)
    have hi7:i=7 := by
      have hne:i≠6 := (Finset.mem_erase.mp hi).1
      exact Fin.ext (by omega)
    subst i
    have h0:G 6 (shapePiv8 s 7)=0 := normBasis25_zero32 s u 6 (by decide)
    rw [h0,zero_smul]
    exact Submodule.zero_mem _
  change G 6-B 6∈firstBasisSpan8 (normBasis25 s u) 6 at hm
  rw [bNorm_common_prefix s u 6 (by decide)] at hm
  have h := vecPoly32_mem_prefix hm
  rw [vecPoly32_sub] at h
  change vecPoly32 (polyToE32 (normPolyBasis25 s u 6))-vecPoly32 (B 6)∈_ at h
  rwa [vecPoly32_polyToE32 (hasCap_mono (by decide) (normPolyBasis25_triangular s u 6).1)] at h

def aProjectorFifthVec (P:Mat33) : E32 :=
  shiftVec32 (acProjectorCenter .square16 P) (acCanonicalBasis .square16 P 6)
def aProjectorFifthInput (P:Mat33) : AReadInput :=
  (acProjectorPrefixCoords .square16 P,aProjectorFifthVec P)
def aProjectorFifthRead (P:Mat33) : Fin 6→ℝ := aVecReadAll (aProjectorFifthInput P)

theorem aProjectorFifth_actual (u:Fin 25→ℝ)
    (hω:(bCenteredPrefix u).h+aShiftA u-(bCenteredPrefix u).d0≠0)
    (hD:(bCenteredPrefix u).D_guard (aShiftA u) (aShiftB u)≠0) :
    aProjectorFifthRead (normProj25 .square16 u)=
      ![aShiftA u,aShiftB u,aShiftOmega u,aShiftPQ u,aShiftPS u,aShiftPX u] := by
  let P:=normProj25 .square16 u
  let M := (vecPoly32 (acCanonicalBasis .square16 P 6)).comp (X+C (bCenter u))
  have hd := actual_norm_pivot_det .square16 u
  have hc : acProjectorCenter .square16 P=bCenter u :=
    acProjectorCenter_cross _ _ u (acCanonical_cross_lower_diff .square16 .square16 u hd)
  have hp:=acCanonicalPrefix_actual .square16 u
  have hm : bShiftLin (bCenter u) (normPolyBasis25 .square16 u 6-vecPoly32 (acCanonicalBasis .square16 P 6)) ∈
      Submodule.map (bShiftLin (bCenter u)) (normPrefixSpan .product20 u 6) := Submodule.mem_map_of_mem (aFifth_canonical_lower_diff u)
  rw [bCenter_prefix_span] at hm
  change ((normPolyBasis25 .square16 u 6-vecPoly32 (acCanonicalBasis .square16 P 6)).comp
    (X+C (bCenter u)))∈V_sub (bCenteredPrefix u) at hm
  rw [sub_comp] at hm
  have hM : M-M_A_poly (bCenteredPrefix u) (aShiftA u) (aShiftB u) (aShiftOmega u) (aShiftP u)∈V_sub (bCenteredPrefix u) := by
    have hv:=Submodule.sub_mem _ (aShiftFifth_mod_V u) hm
    have he : (normPolyBasis25 .square16 u 6).comp (X+C (bCenter u))-
      M_A_poly (bCenteredPrefix u) (aShiftA u) (aShiftB u) (aShiftOmega u) (aShiftP u)-
      ((normPolyBasis25 .square16 u 6).comp (X+C (bCenter u))-M)=
      M-M_A_poly (bCenteredPrefix u) (aShiftA u) (aShiftB u) (aShiftOmega u) (aShiftP u) := by ring
    exact he ▸ hv
  unfold aProjectorFifthRead aProjectorFifthInput aProjectorFifthVec
  rw [hc]
  change aVecReadAll (acProjectorPrefixCoords .square16 P,polyToE32 M)=_
  exact aVecReadAll_exact _ M _ _ _ _ _ _ (by rw [hp];exact hM)
    (by rw [hp]; exact hω) (by rw [hp]; exact hD)

theorem aProjectorFifthRead_contAt {P:Mat33} (hd:(pivotBlock8 (shapePiv8 .square16) P).det≠0)
    (hω:(aProjectorFifthInput P).1 0+aVecReadA (aProjectorFifthInput P)-(aProjectorFifthInput P).1 3≠0)
    (hD:(aVecJ (aProjectorFifthInput P)).det≠0) :
    ContinuousAt aProjectorFifthRead P := by
  have hM : ContinuousAt aProjectorFifthVec P :=
    bShift_continuousAt (acProjectorCenter .square16) (fun Q=>acCanonicalBasis .square16 Q 6)
      (acProjectorCenter_continuousAt _ hd) (acCanonicalRow_continuousAt _ hd 6)
  have hInput : ContinuousAt aProjectorFifthInput P :=
    (acProjectorPrefixCoords_continuousAt _ hd).prodMk hM
  exact (aVecReadAll_contAt _ hω hD).comp hInput

#print axioms aProjectorFifth_actual
#print axioms aProjectorFifthRead_contAt
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart4

-- Source DropUnion.ActualEdgeNoBoundedSubseq
section PhysicalPart5
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section

theorem squareQuotient_tendsto {r:ℕ} {α:Type*} {f:Filter α}
    {G:α→Fin r→E32} {G0:Fin r→E32} (hG:LinearIndependent ℝ G0)
    (hGT:Tendsto G f (𝓝 G0)) {N:α→E32} {N0:E32} (hNT:Tendsto N f (𝓝 N0)) :
    Tendsto (fun t=>gramAnn (G t) (vecProd32 (N t) (N t))) f
      (𝓝 (gramAnn G0 (vecProd32 N0 N0))) := by
  have hAnn := (gramAnnMatrix_continuousAt hG).tendsto.comp hGT
  have hProd := continuous_vecProd32.continuousAt.tendsto.comp (hNT.prodMk_nhds hNT)
  have hmv : Continuous (fun z:Mat33×E32=>matVec33 z.1 z.2) := by
    open StructureCompetition.SemiGeometry StructureCompetition.RealProjection in
    exact pmap_continuous pmap_matVec33
  exact hmv.continuousAt.tendsto.comp (hAnn.prodMk_nhds hProd)

theorem polyAnn_eq_iff_mem {s:ℕ} {G:Fin s→E32} (hG:LinearIndependent ℝ G)
    {U:Submodule ℝ ℝ[X]} (hU:Submodule.span ℝ (Set.range G)=Submodule.map polyToE32 U)
    (hUcap:∀ R∈U,HasCap 32 R) {A B:ℝ[X]} (hA:HasCap 32 A) (hB:HasCap 32 B) :
    gramAnn G (polyToE32 A)=gramAnn G (polyToE32 B) ↔ A-B∈U := by
  rw [←sub_eq_zero,←map_sub,←map_sub,gramAnn_ker_iff hG,hU]
  constructor
  · rintro ⟨R,hR,he⟩
    have hh:=congrArg vecPoly32 he
    rw [vecPoly32_polyToE32 (hUcap R hR),vecPoly32_polyToE32 (hasCap_sub hA hB)] at hh
    rwa [←hh]
  · exact fun h=>Submodule.mem_map_of_mem h

/-- At a non-finite original X-end, every actual sequence of square parameters
approaching that quotient must diverge in norm; no bounded subsequence can
be hidden in a simultaneous moving-base limit. -/
theorem no_bounded_square_subseq {r s:ℕ} {G:ℕ→Fin s→E32} {G0:Fin s→E32}
    (hG:LinearIndependent ℝ G0) (hGT:Tendsto G atTop (𝓝 G0))
    {B:ℕ→Fin r→E32} {B0:Fin r→E32} (hBT:Tendsto B atTop (𝓝 B0))
    (x:ℕ→Fin r→ℝ) {Y0:E32}
    (hY:Tendsto (fun n=>gramAnn (G n)
      (vecProd32 (edgeCompVec (B n) (x n)) (edgeCompVec (B n) (x n)))) atTop (𝓝 Y0))
    (hNo:∀ v:Fin r→ℝ,gramAnn G0 (vecProd32 (edgeCompVec B0 v) (edgeCompVec B0 v))≠Y0) :
    Tendsto (fun n=>‖x n‖) atTop atTop := by
  apply tendsto_atTop.2
  intro M
  by_contra h
  have hfreq : ∃ᶠ n in atTop,x n∈Metric.closedBall 0 M := by
    apply (Filter.Frequently.mono (f:=atTop) (p:=fun n=>¬ M≤‖x n‖)) ?_ ?_
    · simpa only [Filter.Frequently,not_not] using h
    · intro n hn
      rw [Metric.mem_closedBall,dist_zero_right]
      exact (not_le.mp hn).le
  obtain ⟨v,hv,φ,hφ,hxlim⟩ := (isCompact_closedBall (0:Fin r→ℝ) M).tendsto_subseq' hfreq
  have hf := hφ.tendsto_atTop
  have hN := edgeCompVec_continuous.continuousAt.tendsto.comp ((hBT.comp hf).prodMk_nhds hxlim)
  exact hNo v (tendsto_nhds_unique (squareQuotient_tendsto hG (hGT.comp hf) hN) (hY.comp hf))

theorem aActualEdge_norm_diverges {z:ℕ→Fin 8→ℝ} {z0:Fin 8→ℝ} (hz:Tendsto z atTop (𝓝 z0))
    (hD:(prefixCoords z0).D0_drop≠0) (a b ω pQ pS pX:ℝ)
    {G:ℕ→Fin 7→E32} {G0:Fin 7→E32} (hG:LinearIndependent ℝ G0) (hGT:Tendsto G atTop (𝓝 G0))
    (hU:Submodule.span ℝ (Set.range G0)=Submodule.map polyToE32 (aOld (prefixCoords z0) a b ω (eplusPoly pQ pS pX)))
    (x:ℕ→Fin 5→ℝ) {kT kH:ℝ} (hk:kT≠0) {F:ℝ[X]} (hF:F∈EPlus_sub)
    (hY:Tendsto (fun n=>gramAnn (G n)
      (vecProd32 (edgeCompVec (aSquareFullFrame (prefixCoords (z n))) (x n))
        (edgeCompVec (aSquareFullFrame (prefixCoords (z n))) (x n)))) atTop
      (𝓝 (gramAnn G0 (polyToE32 (X*aN (prefixCoords z0) kT kH F))))) :
    Tendsto (fun n=>‖x n‖) atTop atTop := by
  let p:=prefixCoords z0
  have hP:eplusPoly pQ pS pX∈EPlus_sub := (mem_EPlus_iff _).mpr ⟨pQ,pS,pX,rfl⟩
  apply no_bounded_square_subseq hG hGT (continuous_aSquareFullFrame.continuousAt.tendsto.comp hz) x hY
  intro v hv
  have hE:eplusPoly (v 2) (v 3) (v 4)∈EPlus_sub := (mem_EPlus_iff _).mpr ⟨_,_,_,rfl⟩
  have hc:=aN_cap p (v 0) (v 1) hE
  rw [aSquareFullFrame_eq,vecProd32_poly _ _ (hasCap_mono (by decide) hc) (hasCap_mono (by decide) hc),←pow_two] at hv
  have hc2 : HasCap 32 (aN p (v 0) (v 1) (eplusPoly (v 2) (v 3) (v 4))^2) := by
    rw [pow_two]; exact hasCap_mono (by decide) (hasCap_mul hc hc)
  exact (aEdge_Xend_no_finite p hD a b ω hP hE hF hk)
    ((polyAnn_eq_iff_mem hG hU (fun R hR=>hasCap_mono (by decide) (aOld_cap16 p a b ω hP hR))
      hc2 (hasCap_mono (by decide)
      (hasCap_mul hasCap_X (aN_cap p kT kH hF)))).mp hv)

theorem cActualEdge_norm_diverges {z:ℕ→Fin 8→ℝ} {z0:Fin 8→ℝ} (hz:Tendsto z atTop (𝓝 z0))
    {G:ℕ→Fin 6→E32} {G0:Fin 6→E32} (hG:LinearIndependent ℝ G0) (hGT:Tendsto G atTop (𝓝 G0))
    (hU:Submodule.span ℝ (Set.range G0)=Submodule.map polyToE32 (V_sub (prefixCoords z0)))
    (x:ℕ→Fin 4→ℝ) {kH:ℝ} (hk:kH≠0) {F:ℝ[X]} (hF:F∈EPlus_sub)
    (hY:Tendsto (fun n=>gramAnn (G n)
      (vecProd32 (edgeCompVec (cSquareFullFrame (prefixCoords (z n))) (x n))
        (edgeCompVec (cSquareFullFrame (prefixCoords (z n))) (x n)))) atTop
      (𝓝 (gramAnn G0 (polyToE32 (X*lowN (prefixCoords z0) kH F))))) :
    Tendsto (fun n=>‖x n‖) atTop atTop := by
  let p:=prefixCoords z0
  apply no_bounded_square_subseq hG hGT (continuous_cSquareFullFrame.continuousAt.tendsto.comp hz) x hY
  intro v hv
  have hE:eplusPoly (v 1) (v 2) (v 3)∈EPlus_sub := (mem_EPlus_iff _).mpr ⟨_,_,_,rfl⟩
  have hc:=lowN_cap8 p (v 0) hE
  rw [cSquareFullFrame_eq,vecProd32_poly _ _ (hasCap_mono (by decide) hc) (hasCap_mono (by decide) hc),←pow_two] at hv
  have hc2 : HasCap 32 (lowN p (v 0) (eplusPoly (v 1) (v 2) (v 3))^2) := by
    rw [pow_two]; exact hasCap_mono (by decide) (hasCap_mul hc hc)
  exact (cEdge_Xend_no_finite p hE hF hk)
    ((polyAnn_eq_iff_mem hG hU (fun R hR=>hasCap_mono (by decide) (mem_V_sub_props p hR).1)
      hc2 (hasCap_mono (by decide)
      (hasCap_mul hasCap_X (lowN_cap8 p kH hF)))).mp hv)

#print axioms aActualEdge_norm_diverges
#print axioms cActualEdge_norm_diverges
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart5

-- Source DropUnion.EdgeAxisRatio
section PhysicalPart6
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section
theorem axis_ratio_limit {r k:ℕ} {x:ℕ→Fin r→ℝ} {v:Fin r→ℝ}
    (h:Tendsto (fun n=>‖x n‖⁻¹ • x n) atTop (𝓝 v))
    (i:Fin r) (j:Fin k→Fin r) (hi:v i≠0) (hj:∀ a,v (j a)=0) :
    (∀ᶠ n in atTop,x n i≠0) ∧
      Tendsto (fun n=>(x n i)⁻¹ • (fun a=>x n (j a))) atTop (𝓝 0) := by
  have hiT : Tendsto (fun n=>‖x n‖⁻¹*x n i) atTop (𝓝 (v i)) :=
    (continuous_apply i).continuousAt.tendsto.comp h
  have hiNe:=hiT.eventually_ne hi
  have hxNe : ∀ᶠ n in atTop,x n i≠0 := hiNe.mono fun n hn=> (mul_ne_zero_iff.mp hn).2
  refine ⟨hxNe,?_⟩
  rw [tendsto_pi_nhds]
  intro a
  have hjT : Tendsto (fun n=>‖x n‖⁻¹*x n (j a)) atTop (𝓝 0) := by
    rw [←hj a]
    exact (continuous_apply (j a)).continuousAt.tendsto.comp h
  have hv := (hiT.inv₀ hi).mul hjT
  simp only [mul_zero] at hv
  apply hv.congr'
  filter_upwards [hiNe] with n hn
  have hn1 := (mul_ne_zero_iff.mp hn).1
  have hn2 := (mul_ne_zero_iff.mp hn).2
  change (‖x n‖⁻¹*x n i)⁻¹*(‖x n‖⁻¹*x n (j a))=(x n i)⁻¹*x n (j a)
  have hn0:‖x n‖≠0 := by intro h; simp [h] at hn1
  field_simp [hn0,hn2]

theorem axis_denominator_inv_tendsto_zero {r:ℕ} {x:ℕ→Fin r→ℝ} {v:Fin r→ℝ}
    (hx:Tendsto (fun n=>‖x n‖) atTop atTop)
    (h:Tendsto (fun n=>‖x n‖⁻¹ • x n) atTop (𝓝 v))
    (i:Fin r) (hi:v i≠0) :
    Tendsto (fun n=>(x n i)⁻¹) atTop (𝓝 0) := by
  have hiT : Tendsto (fun n=>‖x n‖⁻¹*x n i) atTop (𝓝 (v i)) :=
    (continuous_apply i).continuousAt.tendsto.comp h
  have hs := tendsto_inv_atTop_zero.comp hx
  have ht := hs.mul (hiT.inv₀ hi)
  rw [zero_mul] at ht
  apply ht.congr'
  filter_upwards [hiT.eventually_ne hi] with n hn
  have hn1 := (mul_ne_zero_iff.mp hn).1
  have hn2 := (mul_ne_zero_iff.mp hn).2
  change ‖x n‖⁻¹*(‖x n‖⁻¹*x n i)⁻¹=(x n i)⁻¹
  have hn0:‖x n‖≠0 := by intro h; simp [h] at hn1
  field_simp [hn0,hn2]

#print axioms axis_ratio_limit
#print axioms axis_denominator_inv_tendsto_zero
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart6
