import Ch4Geom.L013
import Ch4Geom.M064

-- Source ActualCFiniteVPrelimContinuous
section PhysicalPart1
namespace MultiplicationBudget.DropUnion
open Set Polynomial Filter Topology Matrix
open scoped Matrix
noncomputable section
set_option maxRecDepth 1800
set_option maxHeartbeats 2000000
private theorem cFiniteVecProd_cont {T:Type*} [TopologicalSpace T] {x y:T→E32}
    (hx:Continuous x) (hy:Continuous y) : Continuous (fun t=>vecProd32 (x t) (y t)):=by
  change Continuous ((fun z:E32×E32=>vecProd32 z.1 z.2) ∘ (fun t:T=>(x t,y t)))
  exact continuous_vecProd32.comp (hx.prodMk hy)

theorem cFiniteVPrelim_contAt (w:CFiniteVecInput) (hj:0<cFiniteVj w):
    ContinuousAt cFiniteVj w ∧ ContinuousAt cFiniteVl w ∧
      ContinuousAt cFiniteVm w ∧ ContinuousAt cFiniteVPi w:=by
  have cz:Continuous (fun t:CFiniteVecInput=>t.1):=continuous_fst
  have cr:Continuous (fun t:CFiniteVecInput=>t.2):=continuous_snd
  have czi (i:Fin 8):ContinuousAt (fun t:CFiniteVecInput=>t.1 i) w:=((continuous_apply i).comp cz).continuousAt
  have cH:Continuous (fun t:CFiniteVecInput=>centeredHVec t.1):=continuous_centeredHVec.comp cz
  have cT:Continuous (fun t:CFiniteVecInput=>centeredTVec t.1):=continuous_centeredTVec.comp cz
  have cj:ContinuousAt cFiniteVj w:=(Real.continuous_sqrt.comp ((continuous_apply 16).comp cr)).continuousAt
  have cj2:ContinuousAt (fun t:CFiniteVecInput=>2*cFiniteVj t) w:=continuousAt_const.mul cj
  have hj2:(2:ℝ)*cFiniteVj w≠0:=by positivity
  have cHS:Continuous cFiniteVHS:=cFiniteVecProd_cont cH continuous_const
  have cHX:Continuous cFiniteVHX:=cFiniteVecProd_cont cH continuous_const
  have cZ0:ContinuousAt cFiniteVZ0 w:=cr.continuousAt.sub
    ((cj.pow 2).smul (cFiniteVecProd_cont cH cH).continuousAt)
  have cZ:ContinuousAt cFiniteVZ w:=cZ0.sub (((continuous_apply 12).continuousAt.comp cZ0).smul cT.continuousAt)
  have cl:ContinuousAt cFiniteVl w:=((continuous_apply 10).continuousAt.comp cZ).div cj2 hj2
  have cm:ContinuousAt cFiniteVm w:=
    (((continuous_apply 9).continuousAt.comp cZ).sub
      ((cj2.mul cl).mul ((continuous_apply 9).continuousAt.comp cHS.continuousAt))).div cj2 hj2
  have cW:ContinuousAt cFiniteVW w:=(cZ.sub ((cj2.mul cl).smul cHS.continuousAt)).sub ((cj2.mul cm).smul cHX.continuousAt)
  have cWi (i:Fin 33):ContinuousAt (fun t=>cFiniteVW t i) w:=(continuous_apply i).continuousAt.comp cW
  have cPi:ContinuousAt cFiniteVPi w:=by
    apply continuousAt_pi.mpr
    intro i;fin_cases i
    · exact (cWi 6).sub ((cWi 8).mul (czi 0))
    · exact (cWi 5).sub ((cWi 8).mul (czi 1))
    · exact (cWi 3).sub ((cWi 8).mul (czi 2))
  exact ⟨cj,cl,cm,cPi⟩
#print axioms cFiniteVPrelim_contAt

end
end MultiplicationBudget.DropUnion

end PhysicalPart1

-- Source ActualCFiniteVReadContinuous
section PhysicalPart2
namespace MultiplicationBudget.DropUnion
open Set Polynomial Filter Topology
noncomputable section
set_option maxRecDepth 1800
set_option maxHeartbeats 700000
def cFiniteKInputOf (w:CFiniteVecInput):CFiniteKInput:=
  (w.1,cFiniteVj w,cFiniteVl w,cFiniteVm w,cFiniteVPi w)

theorem cFiniteKInputOf_contAt (w:CFiniteVecInput) (hj:0<cFiniteVj w):
    ContinuousAt cFiniteKInputOf w:=by
  obtain ⟨cj,cl,cm,cPi⟩:=cFiniteVPrelim_contAt w hj
  exact continuous_fst.continuousAt.prodMk (cj.prodMk (cl.prodMk (cm.prodMk cPi)))

theorem cFiniteVk_contAt (w:CFiniteVecInput) (hD:(prefixCoords w.1).D0_drop≠0)
    (hj:0<cFiniteVj w)
    (hg:cGuard1 (prefixCoords w.1) (cFiniteVj w) (cFiniteVl w)≠0 ∨
      cGuard2 (prefixCoords w.1) (cFiniteVj w) (cFiniteVm w)≠0):
    ContinuousAt cFiniteVk w:=by
  change ContinuousAt (cFiniteKRecover ∘ cFiniteKInputOf) w
  exact ContinuousAt.comp (f:=cFiniteKInputOf) (g:=cFiniteKRecover)
    (cFiniteKRecover_contAt (cFiniteKInputOf w) hD hg) (cFiniteKInputOf_contAt w hj)

theorem cFiniteVRead_contAt (w:CFiniteVecInput) (hD:(prefixCoords w.1).D0_drop≠0)
    (hj:0<cFiniteVj w)
    (hg:cGuard1 (prefixCoords w.1) (cFiniteVj w) (cFiniteVl w)≠0 ∨
      cGuard2 (prefixCoords w.1) (cFiniteVj w) (cFiniteVm w)≠0):
    ContinuousAt cFiniteVRead w:=by
  obtain ⟨cj,cl,cm,_⟩:=cFiniteVPrelim_contAt w hj
  have ck:ContinuousAt cFiniteVk w:=cFiniteVk_contAt w hD hj hg
  have czi (i:Fin 8):ContinuousAt (fun t:CFiniteVecInput=>t.1 i) w:=
    ((continuous_apply i).comp continuous_fst).continuousAt
  have cd:ContinuousAt (fun t:CFiniteVecInput=>(prefixCoords t.1).delta) w:=(czi 3).sub (czi 0)
  have ce:ContinuousAt (fun t:CFiniteVecInput=>(prefixCoords t.1).eps) w:=(czi 4).sub (czi 1)
  unfold cFiniteVRead
  apply continuousAt_pi.mpr;intro i;fin_cases i
  · exact cj
  · exact ck
  · exact cl.add (cd.mul ck)
  · exact cm.add (ce.mul ck)

#print axioms cFiniteVk_contAt
#print axioms cFiniteVRead_contAt
end
end MultiplicationBudget.DropUnion

end PhysicalPart2

-- Source ActualCFiniteProjectorCompose
section PhysicalPart3
namespace MultiplicationBudget.DropUnion
open Set Polynomial Filter Topology
noncomputable section
set_option maxRecDepth 1800
set_option maxHeartbeats 700000

/-- Original noncollision conditions are transported in independent
data coordinates. No concrete normalized polynomial projector is
unfolded while obtaining the two guards. -/
theorem cFiniteVGuard_of_read (w:CFiniteVecInput) (x:Fin 4→ℝ) (p:PrefixParams)
    (hp:prefixCoords w.1=p) (hr:cFiniteVRead w=x) (hj:0<x 0)
    (hg:cGuard1 p (x 0) (x 2-p.delta*x 1)≠0 ∨ cGuard2 p (x 0) (x 3-p.eps*x 1)≠0):
    0<cFiniteVj w ∧ (cGuard1 (prefixCoords w.1) (cFiniteVj w) (cFiniteVl w)≠0 ∨
      cGuard2 (prefixCoords w.1) (cFiniteVj w) (cFiniteVm w)≠0):=by
  have hjr:cFiniteVj w=x 0:=congrFun hr 0
  have hkr:cFiniteVk w=x 1:=congrFun hr 1
  have hlr:cFiniteVl w+(prefixCoords w.1).delta*cFiniteVk w=x 2:=congrFun hr 2
  have hmr:cFiniteVm w+(prefixCoords w.1).eps*cFiniteVk w=x 3:=congrFun hr 3
  have hl:cFiniteVl w=x 2-p.delta*x 1:=by rw [hp,hkr] at hlr;linarith
  have hm:cFiniteVm w=x 3-p.eps*x 1:=by rw [hp,hkr] at hmr;linarith
  refine ⟨by rw [hjr];exact hj,?_⟩
  rw [hp,hjr,hl,hm]
  exact hg

/-- Actual projector-input map as a continuous composition in arbitrary
matrix P, using the original pivot and prefix determinant conditions. -/
theorem cFiniteProjectorInput_contAt (P:Mat33)
    (hd:(pivotBlock8 (shapePiv8 .product24) P).det≠0)
    (hD:(prefixCoords (cFiniteProjectorInput P).1).D0_drop≠0):
    ContinuousAt cFiniteProjectorInput P:=by
  unfold cFiniteProjectorInput
  exact (acProjectorPrefixCoords_continuousAt .product24 hd).prodMk
    (cProjectorSquareQuotient_contAt hd hD)

/-- Generic matrix composition, all original mathematical hypotheses.
Keeping P opaque avoids elaborating its generating 25-slot program. -/
theorem cFiniteProjectorRead_of_data (P:Mat33) (x:Fin 4→ℝ) (p:PrefixParams)
    (hd:(pivotBlock8 (shapePiv8 .product24) P).det≠0)
    (hp:prefixCoords (cFiniteProjectorInput P).1=p) (hD:p.D0_drop≠0)
    (hr:cFiniteProjectorNRead P=x) (hj:0<x 0)
    (hg:cGuard1 p (x 0) (x 2-p.delta*x 1)≠0 ∨ cGuard2 p (x 0) (x 3-p.eps*x 1)≠0):
    ContinuousAt cFiniteProjectorNRead P:=by
  let w:=cFiniteProjectorInput P
  have hwD:(prefixCoords w.1).D0_drop≠0:=by rw [hp];exact hD
  have hr':cFiniteVRead w=x:=hr
  obtain ⟨hjw,hgw⟩:=cFiniteVGuard_of_read w x p hp hr' hj hg
  have hV:ContinuousAt cFiniteVRead w:=cFiniteVRead_contAt w hwD hjw hgw
  have hI:ContinuousAt cFiniteProjectorInput P:=cFiniteProjectorInput_contAt P hd hwD
  change ContinuousAt (cFiniteVRead ∘ cFiniteProjectorInput) P
  exact ContinuousAt.comp (f:=cFiniteProjectorInput) (g:=cFiniteVRead) hV hI

#print axioms cFiniteVGuard_of_read
#print axioms cFiniteProjectorRead_of_data
end
end MultiplicationBudget.DropUnion

end PhysicalPart3

-- Source ActualCFiniteNContinuous
section PhysicalPart4
namespace MultiplicationBudget.DropUnion
open Set Polynomial Filter Topology
noncomputable section
set_option maxRecDepth 1800
set_option maxHeartbeats 700000

/-- Continuous original C projector inverse at every retained positive-H
finite point. All guard and pivot inputs are proved for the actual
normalized original program; no extra assumption on a raw inverse. -/
theorem cFiniteProjectorNRead_contAt (u:Fin 25→ℝ)
    (hD:(bCenteredPrefix u).D0_drop≠0) (hj:0<cDiffJ u)
    (hg:cGuard1 (bCenteredPrefix u) (cDiffJ u) (cDiffS u-(bCenteredPrefix u).delta*cDiffQ u)≠0 ∨
      cGuard2 (bCenteredPrefix u) (cDiffJ u) (cDiffX u-(bCenteredPrefix u).eps*cDiffQ u)≠0):
    ContinuousAt cFiniteProjectorNRead (normProj25 .product24 u) :=by
  exact cFiniteProjectorRead_of_data (normProj25 .product24 u) (cActualNCoords u)
    (bCenteredPrefix u) (actual_norm_pivot_det .product24 u) (acCanonicalPrefix_actual .product24 u)
    hD (cFiniteProjectorNRead_exact u hD hj hg) hj hg

#print axioms cFiniteProjectorNRead_contAt
end
end MultiplicationBudget.DropUnion

end PhysicalPart4

-- Source ActualCFiniteChartRead
section PhysicalPart5
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section
set_option maxRecDepth 1800
set_option maxHeartbeats 900000

/-- Full C finite read, using the true positive finite N read. The last
five coordinates correct the original fifth representative in its
actual lower prefix before recovering the sixth gate. -/
def cFiniteChartRead (P:Mat33):CFiniteChartCoords:=
  let z:=acProjectorPrefixCoords .product24 P
  let m:=cProjectorMeanRead P
  let n:=cFiniteProjectorNRead P
  let w:=cProjectorTermWRead P
  let u:=cProjectorTermURead P
  let d:=(cProjectorTermInput P).2.1-cFiniteFifthVec z m n
  (acProjectorCenter .product24 P,z,m,n,w,u+acLowRead z d)

/-- Continuity of the true vector-level fifth representative in arbitrary
actual projector coordinates; the moving finite N is supplied by the
genuine original inverse theorem. -/
theorem cFiniteFifthReadVec_contAt (P:Mat33)
    (cz:ContinuousAt (acProjectorPrefixCoords .product24) P)
    (cm:ContinuousAt cProjectorMeanRead P)
    (cn:ContinuousAt cFiniteProjectorNRead P):
    ContinuousAt (fun R:Mat33=>cFiniteFifthVec (acProjectorPrefixCoords .product24 R)
      (cProjectorMeanRead R) (cFiniteProjectorNRead R)) P:=by
  exact cFiniteFifthComp_contAt (z:=acProjectorPrefixCoords .product24)
    (m:=cProjectorMeanRead) (n:=cFiniteProjectorNRead) cz cm cn

theorem cFiniteChartRead_of_continuous_data (P:Mat33)
    (cc:ContinuousAt (acProjectorCenter .product24) P)
    (cz:ContinuousAt (acProjectorPrefixCoords .product24) P)
    (cm:ContinuousAt cProjectorMeanRead P)
    (cn:ContinuousAt cFiniteProjectorNRead P)
    (cw:ContinuousAt cProjectorTermWRead P) (cu:ContinuousAt cProjectorTermURead P)
    (ci:ContinuousAt cProjectorTermInput P):
    ContinuousAt cFiniteChartRead P:=by
  have cp:ContinuousAt (fun R:Mat33=>(cProjectorTermInput R).2.1) P:=
    (continuous_fst.comp continuous_snd).continuousAt.comp ci
  have cq:=cFiniteFifthReadVec_contAt P cz cm cn
  have cd:ContinuousAt (fun R:Mat33=>(cProjectorTermInput R).2.1-
      cFiniteFifthVec (acProjectorPrefixCoords .product24 R)
      (cProjectorMeanRead R) (cFiniteProjectorNRead R)) P:=cp.sub cq
  have cΔ:ContinuousAt (fun R:Mat33=>acLowRead (acProjectorPrefixCoords .product24 R)
    ((cProjectorTermInput R).2.1-cFiniteFifthVec (acProjectorPrefixCoords .product24 R)
      (cProjectorMeanRead R) (cFiniteProjectorNRead R))) P:=
    continuous_acLowRead.continuousAt.comp (cz.prodMk cd)
  exact cc.prodMk (cz.prodMk (cm.prodMk (cn.prodMk (cw.prodMk (cu.add cΔ)))))

#print axioms cFiniteFifthReadVec_contAt
#print axioms cFiniteChartRead_of_continuous_data
end
end MultiplicationBudget.DropUnion

end PhysicalPart5

-- Source ActualCFiniteTerminalCorrection
section PhysicalPart6
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section
set_option maxRecDepth 1800
set_option maxHeartbeats 900000

/-- Changing the fifth polynomial by its true lower-prefix representative
changes the terminal lower coordinates by acLowRead; the final terminal
residual remains in the same old space. -/
theorem cFiniteTerminalCorrection (p:PrefixParams) (z:Fin 8→ℝ) (Pc P Zc W:ℝ[X])
    (Ua:Fin 5→ℝ) (hp:prefixCoords z=p) (hPdiff:Pc-P∈V_sub p)
    (hW:W∈EPlus_sub)
    (hEq:Zc-cTerminal p Pc (cChartU p Ua) W∈V_sub p⊔Submodule.span ℝ ({Pc}:Set ℝ[X])):
    Zc-cTerminal p P (cChartU p (Ua+acLowRead z (polyToE32 (Pc-P)))) W∈
      V_sub p⊔Submodule.span ℝ ({P}:Set ℝ[X]):=by
  let d:=acLowRead z (polyToE32 (Pc-P))
  have hDrep:Pc-P=cChartU p d+C ((Pc-P).coeff 0):=by
    have he:=acLowRead_repr z (Pc-P) (by rw [hp];exact hPdiff)
    dsimp only at he
    rw [hp] at he
    exact he
  have hOld:V_sub p⊔Submodule.span ℝ ({Pc}:Set ℝ[X])=V_sub p⊔Submodule.span ℝ ({P}:Set ℝ[X]) := by
    apply le_antisymm
    · apply sup_le le_sup_left
      apply Submodule.span_le.mpr;intro x hx;rw [Set.mem_singleton_iff] at hx;subst x
      have hPmem:P∈V_sub p⊔Submodule.span ℝ ({P}:Set ℝ[X]):=
        Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
      have hh:=Submodule.add_mem _ (Submodule.mem_sup_left hPdiff) hPmem
      rwa [sub_add_cancel] at hh
    · apply sup_le le_sup_left
      apply Submodule.span_le.mpr;intro x hx;rw [Set.mem_singleton_iff] at hx;subst x
      have hPmem:Pc∈V_sub p⊔Submodule.span ℝ ({Pc}:Set ℝ[X]):=
        Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
      have hh:=Submodule.sub_mem _ hPmem (Submodule.mem_sup_left hPdiff)
      rwa [sub_sub_cancel] at hh
  change Zc-cTerminal p P (cChartU p (Ua+d)) W∈_
  rw [hOld] at hEq
  rw [cChartU_add]
  have hConst:cTerminal p Pc (cChartU p Ua) W-
      cTerminal p P (cChartU p Ua+cChartU p d) W=
      C ((Pc-P).coeff 0)*(H_drop p+W):=by
    unfold cTerminal
    have he:Pc=P+cChartU p d+C ((Pc-P).coeff 0):=by rw [add_assoc,←hDrep];ring
    conv_lhs => rw [he]
    ring
  have hq:C ((Pc-P).coeff 0)*(H_drop p+W)∈V_sub p:=by
    rw [←poly_smul]
    exact Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.subset_span ⟨4,rfl⟩) (aEPlus_le_V _ hW))
  have hh:=Submodule.add_mem _ hEq (Submodule.mem_sup_left (hConst.symm ▸ hq))
  convert hh using 1
  ring

#print axioms cFiniteTerminalCorrection
end
end MultiplicationBudget.DropUnion

end PhysicalPart6

-- Source ActualCFiniteFifthDiff
section PhysicalPart7
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section
set_option maxRecDepth 1800
set_option maxHeartbeats 700000

/-- The original finite C read reconstructs the fifth polynomial modulo
the original V space, with the true finite N (not an infinity chart). -/
theorem cFiniteChartActualP_diff (u:Fin 25→ℝ) (hD:(bCenteredPrefix u).D0_drop≠0)
    (hj:0<cDiffJ u)
    (hg:cGuard1 (bCenteredPrefix u) (cDiffJ u) (cDiffS u-(bCenteredPrefix u).delta*cDiffQ u)≠0 ∨
      cGuard2 (bCenteredPrefix u) (cDiffJ u) (cDiffX u-(bCenteredPrefix u).eps*cDiffQ u)≠0):
    let P0:=normProj25 .product24 u
    let p:=bCenteredPrefix u
    let m:=cProjectorMeanRead P0
    let n:=cFiniteProjectorNRead P0
    cProjectorFifthPoly P0-cFifth p (cChartMean p m) (cChartMean p n)∈V_sub p:=by
  intro P0 p m n
  have hm:cChartMean p m=lowN p (cMeanJ u) (eplusPoly (cMeanQ u) (cMeanS u) (cMeanX u)):=by
    unfold m P0
    rw [cProjectorMeanRead_actual u hD]
    rfl
  have hn:cChartMean p n=lowN p (cDiffJ u) (eplusPoly (cDiffQ u) (cDiffS u) (cDiffX u)):=by
    unfold n P0
    rw [cFiniteProjectorNRead_exact u hD hj hg]
    rfl
  rw [hm,hn]
  have hd:=Submodule.sub_mem _ (cActualFifth_mod_V u) (cProjectorFifth_diff_raw u)
  convert hd using 1
  ring

#print axioms cFiniteChartActualP_diff
end
end MultiplicationBudget.DropUnion

end PhysicalPart7

-- Source ActualCFiniteTerminalDiff
section PhysicalPart8
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section
set_option maxRecDepth 1800
set_option maxHeartbeats 900000

theorem cFiniteChartActualZ_diff (u:Fin 25→ℝ) (hD:(bCenteredPrefix u).D0_drop≠0)
    (hK:K_drop (bCenteredPrefix u) (cTermW u)≠0) (hj:0<cDiffJ u)
    (hg:cGuard1 (bCenteredPrefix u) (cDiffJ u) (cDiffS u-(bCenteredPrefix u).delta*cDiffQ u)≠0 ∨
      cGuard2 (bCenteredPrefix u) (cDiffJ u) (cDiffX u-(bCenteredPrefix u).eps*cDiffQ u)≠0):
    let P0:=normProj25 .product24 u
    let p:=bCenteredPrefix u
    let w:=cFiniteChartRead P0
    let P:=cFifth p (cChartMean p w.2.2.1) (cChartMean p w.2.2.2.1)
    let Z:=cTerminal p P (cChartU p w.2.2.2.2.2)
      (eplusPoly (w.2.2.2.2.1 0) (w.2.2.2.2.1 1) (w.2.2.2.2.1 2))
    cProjectorLastPoly P0-Z∈V_sub p⊔Submodule.span ℝ ({P}:Set ℝ[X]):=by
  intro P0 p w P Z
  let Pc:=cProjectorFifthPoly P0
  let Zc:=cProjectorLastPoly P0
  let z:=acProjectorPrefixCoords .product24 P0
  let Ua:=cProjectorTermURead P0
  let Wa:=cProjectorTermWRead P0
  have hp:=acCanonicalPrefix_actual .product24 u
  have hPdiff:Pc-P∈V_sub p:=cFiniteChartActualP_diff u hD hj hg
  have hW:eplusPoly (Wa 0) (Wa 1) (Wa 2)=cTermW u:=cProjectorTermWRead_actual u
  have hEq:Zc-cTerminal p Pc (cChartU p Ua) (cTermW u)∈
      V_sub p⊔Submodule.span ℝ ({Pc}:Set ℝ[X]):=cProjectorTermURead_actual u hD hK
  have ht:=cFiniteTerminalCorrection p z Pc P Zc (cTermW u) Ua hp hPdiff (cTermW_mem u) hEq
  have hZ:Z=cTerminal p P (cChartU p (Ua+acLowRead z (polyToE32 (Pc-P)))) (cTermW u):=by
    unfold Z w cFiniteChartRead
    dsimp only
    rw [hW]
    change cTerminal p P
      (cChartU p (Ua+acLowRead z ((cProjectorTermInput P0).2.1-
        cFiniteFifthVec z (cProjectorMeanRead P0) (cFiniteProjectorNRead P0)))) (cTermW u)=_
    rw [cProjectorTermInput_poly,cFiniteFifthVec_poly,←map_sub,hp]
    rfl
  rw [hZ]
  exact ht

#print axioms cFiniteChartActualZ_diff
end
end MultiplicationBudget.DropUnion

end PhysicalPart8

-- Source ActualCFiniteTerminalTop
section PhysicalPart9
namespace MultiplicationBudget.DropUnion
open Set Polynomial
noncomputable section
set_option maxHeartbeats 700000

theorem cFiniteTerminal_top (p:PrefixParams) (m n:Fin 4→ℝ) (b:Fin 3→ℝ) (u:Fin 5→ℝ):
    HasCap 32 (cTerminal p (cFifth p (cChartMean p m) (cChartMean p n)) (cChartU p u)
      (eplusPoly (b 0) (b 1) (b 2))) ∧
    (cTerminal p (cFifth p (cChartMean p m) (cChartMean p n)) (cChartU p u)
      (eplusPoly (b 0) (b 1) (b 2))).coeff 32=1:=by
  let P:=cFifth p (cChartMean p m) (cChartMean p n)
  let U:=cChartU p u
  let D:=H_drop p+eplusPoly (b 0) (b 1) (b 2)
  have hm:HasCap 8 (cChartMean p m):=lowN_cap8 _ _ ((mem_EPlus_iff _).mpr ⟨_,_,_,rfl⟩)
  have hn:HasCap 8 (cChartMean p n):=lowN_cap8 _ _ ((mem_EPlus_iff _).mpr ⟨_,_,_,rfl⟩)
  obtain ⟨hP,h24,_⟩:=cFifth_top_generic p hm hn
  have hU:HasCap 12 U:=aN_cap _ _ _ ((mem_EPlus_iff _).mpr ⟨_,_,_,rfl⟩)
  have hPU:HasCap 24 (P+U):=hasCap_add hP (hasCap_mono (by decide) hU)
  have h24':(P+U).coeff 24=1:=by rw [coeff_add,h24,hU 24 (by decide),add_zero]
  have hD:HasCap 8 D:=hasCap_add (hasCap_H _) (hasCap_mono (by decide) (hasCap_eplus _ _ _))
  have h8:D.coeff 8=1:=by unfold D;rw [coeff_add,coeff_H_8,hasCap_eplus _ _ _ 8 (by decide),add_zero]
  exact ⟨hasCap_mul hPU hD,by change ((P+U)*D).coeff 32=1;rw [show (32:ℕ)=24+8 by decide,coeff_top_mul hPU hD,h24',h8,mul_one]⟩

#print axioms cFiniteTerminal_top
end
end MultiplicationBudget.DropUnion

end PhysicalPart9
