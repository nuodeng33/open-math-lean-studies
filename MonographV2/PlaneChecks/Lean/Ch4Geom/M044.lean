module
public import Ch4Geom.M043
public import Ch4Geom.M039
public import Ch4Geom.M022

-- Source BDivisorObservedResidual
section PhysicalPart1
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Polynomial Matrix Filter Topology
noncomputable section
set_option maxHeartbeats 1000000

def divisorObsA (z:DivisorFifthInput) : Fin 3→ℝ :=
  -pi8653 (prefixCoords z.1) (K0_drop (prefixCoords z.1)^2)
def divisorObsB (z:DivisorFifthInput) : Fin 3→ℝ :=
  divisorQ2 (prefixCoords z.1) (divisorObsL z 0) (divisorObsL z 1) (divisorObsL z 2)
def divisorObsC (z:DivisorFifthInput) : Fin 3→ℝ :=
  let p:=prefixCoords z.1
  divisorQ1Base p (divisorObsL z 0) (divisorObsL z 1) (divisorObsL z 2)-
    (J_mat p (p.h-p.delta) (p.B-p.eps)).mulVec ![0,divisorObsW z 0,divisorObsW z 1]

theorem divisorObsCoeffs_continuousAt (z:DivisorFifthInput):
    ContinuousAt divisorObsA z ∧ ContinuousAt divisorObsB z ∧ ContinuousAt divisorObsC z := by
  obtain ⟨hl,hw,_,_⟩:=divisorObs_continuousAt z
  have hlc (i:Fin 3):ContinuousAt (fun t=>divisorObsL t i) z:=
    (continuous_apply i).continuousAt.comp hl
  have hwc (i:Fin 2):ContinuousAt (fun t=>divisorObsW t i) z:=
    (continuous_apply i).continuousAt.comp hw
  refine ⟨?_,?_,?_⟩
  · apply continuousAt_pi.mpr;intro i
    unfold divisorObsA
    simp_rw [pi8653_K0_sq]
    fin_cases i <;> simp [prefixCoords,PrefixParams.delta,PrefixParams.eps] <;> fun_prop
  · apply continuousAt_pi.mpr;intro i
    fin_cases i <;> simp [divisorObsB,divisorQ2,prefixCoords] <;> fun_prop
  · have hm (t:DivisorFifthInput):
        let p:=prefixCoords t.1
        (J_mat p (p.h-p.delta) (p.B-p.eps)).mulVec ![0,divisorObsW t 0,divisorObsW t 1]=
          ![divisorObsW t 0,divisorObsW t 1,
            (p.B-p.eps)*divisorObsW t 0+(p.h-p.delta)*divisorObsW t 1] := by
      intro p
      funext i
      simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_three]
      fin_cases i
      · change (p.h-p.delta-p.h)*0+1*divisorObsW t 0+0*divisorObsW t 1=divisorObsW t 0
        ring
      · change (p.B-p.eps-p.B)*0+0*divisorObsW t 0+1*divisorObsW t 1=divisorObsW t 1
        ring
      · change -p.chi*0+(p.B-p.eps)*divisorObsW t 0+(p.h-p.delta)*divisorObsW t 1=
          (p.B-p.eps)*divisorObsW t 0+(p.h-p.delta)*divisorObsW t 1
        ring
    unfold divisorObsC
    simp_rw [hm]
    apply continuousAt_pi.mpr;intro i
    fin_cases i <;> simp [divisorQ1Base,prefixCoords,PrefixParams.delta,PrefixParams.eps] <;> fun_prop

/-- The actual cubic coefficients are computed entirely from continuous
observed canonical fifth rows. The latent coordinates remain genuine
original finite B parameters, with an arbitrary canonical old shift. -/
theorem divisorObs_exact_actual (z:DivisorFifthInput) (ρ a s x:ℝ) (l:Fin 3→ℝ)
    (q:ℝ[X]) (hq:q∈V_sub (prefixCoords z.1))
    (he:vecPoly32 z.2=M_B_poly (prefixCoords z.1) ρ (eplusPoly a s x)
       (eplusPoly (l 0) (l 1) (l 2))+q):
    let p:=prefixCoords z.1
    let c:=divisorC ρ a l
    divisorObsL z=divisorLPrimeCoords p ρ l ∧
    divisorObsW z=![divisorW0S p ρ a s l,divisorW0X p ρ a x l] ∧
    divisorObsResidual z=
      c • divisorObsK z+(c*ρ) • ![0,0,p.D0_drop]+
       (ρ^3) • divisorObsA z+(ρ^2) • divisorObsB z+ρ • divisorObsC z := by
  intro p c
  let lp:=divisorLPrimeCoords p ρ l
  let wS:=divisorW0S p ρ a s l
  let wX:=divisorW0X p ρ a x l
  obtain ⟨hL,hW,hR⟩:=divisorActualFifth_read p ρ a s x l q hq
  change bDivisorLprime p (M_B_poly p ρ (eplusPoly a s x) (eplusPoly (l 0) (l 1) (l 2))+q)=
    eplusPoly (lp 0) (lp 1) (lp 2) at hL
  rw [←he] at hL hW hR
  have hLc:divisorObsL z=lp:=by
    have h:eplusPoly (divisorObsL z 0) (divisorObsL z 1) (divisorObsL z 2)=eplusPoly (lp 0) (lp 1) (lp 2):=hL
    have h4:=congrArg (fun P:ℝ[X]=>P.coeff 4) h
    have h2:=congrArg (fun P:ℝ[X]=>P.coeff 2) h
    have h1:=congrArg (fun P:ℝ[X]=>P.coeff 1) h
    norm_num [eplusPoly,Q_poly,S_poly,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X] at h4 h2 h1
    funext i;fin_cases i
    · exact h4
    · exact h2
    · exact h1
  have hWc:divisorObsW z=![wS,wX]:=by
    have h:eplusPoly 0 (divisorObsW z 0) (divisorObsW z 1)=eplusPoly 0 wS wX:=hW
    have h2:=congrArg (fun P:ℝ[X]=>P.coeff 2) h
    have h1:=congrArg (fun P:ℝ[X]=>P.coeff 1) h
    norm_num [eplusPoly,Q_poly,S_poly,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X] at h2 h1
    funext i;fin_cases i
    · exact h2
    · exact h1
  have hK:divisorObsK z=K_drop p (eplusPoly (lp 0) (lp 1) (lp 2)):=by
    unfold divisorObsK;rw [hL]
  refine ⟨hLc,hWc,?_⟩
  unfold divisorObsA divisorObsB divisorObsC
  rw [hLc,hWc,hK]
  change bDivisorResidualRead p (vecPoly32 z.2)=_
  rw [hR]
  simp only [smul_neg,sub_eq_add_neg,Matrix.cons_val_zero,Matrix.cons_val_one]
  rfl

#print axioms divisorObsCoeffs_continuousAt
#print axioms divisorObs_exact_actual
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart1

-- Source BDivisorResidualInverse
section PhysicalPart2
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Filter Topology
noncomputable section

/-- The EXACT first two rows of DROP-B's residual (the cρD0 term lives
only in the third row). Eliminate c using K₁R₀−K₀R₁; the original moving
K,L' and coefficients may vary. The assumption is the actual row identity,
not any assumed boundedness of latent ρ/c or existence of inverse branches. -/
theorem bDivisorResidualInverse_tendsto
    (K0 K1 A0 A1 B0 B1 C0 C1 R0 R1 ρ c : ℕ→ℝ)
    (k0 k1 a0 a1 b0 b1 c0 c1 r d:ℝ)
    (hK0:Tendsto K0 atTop (𝓝 k0)) (hK1:Tendsto K1 atTop (𝓝 k1))
    (hA0:Tendsto A0 atTop (𝓝 a0)) (hA1:Tendsto A1 atTop (𝓝 a1))
    (hB0:Tendsto B0 atTop (𝓝 b0)) (hB1:Tendsto B1 atTop (𝓝 b1))
    (hC0:Tendsto C0 atTop (𝓝 c0)) (hC1:Tendsto C1 atTop (𝓝 c1))
    (hk1:k1≠0)
    (ha:k1*a0-k0*a1< -(1/2)) (hb:|k1*b0-k0*b1|<1/2)
    (hc:k1*c0-k0*c1< -(1/2))
    (hR0:Tendsto R0 atTop (𝓝 (d*k0+a0*r^3+b0*r^2+c0*r)))
    (hR1:Tendsto R1 atTop (𝓝 (d*k1+a1*r^3+b1*r^2+c1*r)))
    (he0:∀ n,R0 n=c n*K0 n+A0 n*(ρ n)^3+B0 n*(ρ n)^2+C0 n*ρ n)
    (he1:∀ n,R1 n=c n*K1 n+A1 n*(ρ n)^3+B1 n*(ρ n)^2+C1 n*ρ n) :
    Tendsto ρ atTop (𝓝 r) ∧ Tendsto c atTop (𝓝 d) := by
  let A:=fun n=>K1 n*A0 n-K0 n*A1 n
  let B:=fun n=>K1 n*B0 n-K0 n*B1 n
  let C:=fun n=>K1 n*C0 n-K0 n*C1 n
  let a:=k1*a0-k0*a1
  let b:=k1*b0-k0*b1
  let d1:=k1*c0-k0*c1
  have hA:Tendsto A atTop (𝓝 a):=(hK1.mul hA0).sub (hK0.mul hA1)
  have hB:Tendsto B atTop (𝓝 b):=(hK1.mul hB0).sub (hK0.mul hB1)
  have hC:Tendsto C atTop (𝓝 d1):=(hK1.mul hC0).sub (hK0.mul hC1)
  have hg:∀ᶠ n in atTop,A n≤-(1/2) ∧ |B n|≤1/2 ∧ C n≤-(1/2):=by
    filter_upwards [hA.eventually (gt_mem_nhds ha),
      (continuous_abs.continuousAt.tendsto.comp hB).eventually (gt_mem_nhds hb),
      hC.eventually (gt_mem_nhds hc)] with n hna hnb hnc
    exact ⟨hna.le,hnb.le,hnc.le⟩
  have hObs:Tendsto (fun n=>K1 n*R0 n-K0 n*R1 n) atTop
      (𝓝 (a*r^3+b*r^2+d1*r)):=by
    have hh:=(hK1.mul hR0).sub (hK0.mul hR1)
    have he:k1*(d*k0+a0*r^3+b0*r^2+c0*r)-k0*(d*k1+a1*r^3+b1*r^2+c1*r)=a*r^3+b*r^2+d1*r:=by
      unfold a b d1;ring
    rw [he] at hh
    exact hh
  have hRef:Tendsto (fun n=>A n*r^3+B n*r^2+C n*r) atTop
      (𝓝 (a*r^3+b*r^2+d1*r)):=
    ((hA.mul tendsto_const_nhds).add (hB.mul tendsto_const_nhds)).add (hC.mul tendsto_const_nhds)
  have hdiff:Tendsto (fun n=>(A n*(ρ n)^3+B n*(ρ n)^2+C n*ρ n)-
      (A n*r^3+B n*r^2+C n*r)) atTop (𝓝 0):=by
    have hh:=hObs.sub hRef
    rw [sub_self] at hh
    apply hh.congr
    intro n
    rw [he0 n,he1 n]
    unfold A B C
    ring
  have hr:=bDivisorCubic_inverse_tendsto A B C ρ r hg hdiff
  refine ⟨hr,?_⟩
  have hN:Tendsto (fun n=>R1 n-A1 n*(ρ n)^3-B1 n*(ρ n)^2-C1 n*ρ n) atTop
      (𝓝 (d*k1)):=by
    have hh:=((hR1.sub (hA1.mul (hr.pow 3))).sub (hB1.mul (hr.pow 2))).sub (hC1.mul hr)
    have he:d*k1+a1*r^3+b1*r^2+c1*r-a1*r^3-b1*r^2-c1*r=d*k1:=by ring
    rw [he] at hh
    exact hh
  have hdiv:=hN.div hK1 hk1
  rw [mul_div_cancel_right₀ _ hk1] at hdiv
  apply hdiv.congr'
  filter_upwards [hK1.eventually_ne hk1] with n hn
  change (R1 n-A1 n*(ρ n)^3-B1 n*(ρ n)^2-C1 n*ρ n)/K1 n=c n
  rw [he1 n]
  have he:c n*K1 n+A1 n*(ρ n)^3+B1 n*(ρ n)^2+C1 n*ρ n-
      A1 n*(ρ n)^3-B1 n*(ρ n)^2-C1 n*ρ n=c n*K1 n:=by ring
  rw [he,mul_div_cancel_right₀ _ hn]

#print axioms bDivisorResidualInverse_tendsto
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart2

-- Source BDivisorActualRhoRecovery
section PhysicalPart3
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Polynomial Set Matrix Filter Topology
noncomputable section
set_option maxHeartbeats 1000000

def divisorCenterPrefix : Fin 8→ℝ := ![1,0,0,1,0,0,0,0]
def divisorCenterL : Fin 3→ℝ := ![0,0,1]

/-- Exact numerical observation at the genuine crossing sample, invariant
under every canonical fifth-column old-space correction q. -/
theorem divisorCenter_observations (z:DivisorFifthInput)
    (hp:z.1=divisorCenterPrefix) (q:ℝ[X]) (hq:q∈V_sub (prefixCoords z.1))
    (hP:vecPoly32 z.2=M_B_poly (prefixCoords z.1) 0 (eplusPoly 0 1 0) X+q):
    divisorObsK z=![0,1,0] ∧ divisorObsA z= ![-1,0,0] ∧
      divisorObsB z=![0,2,2] ∧ divisorObsC z= ![-1,0,0] ∧ divisorObsResidual z=0 := by
  have hLX:eplusPoly (divisorCenterL 0) (divisorCenterL 1) (divisorCenterL 2)=X:=by
    simp [divisorCenterL,eplusPoly]
  have hP':vecPoly32 z.2=M_B_poly (prefixCoords z.1) 0 (eplusPoly 0 1 0)
      (eplusPoly (divisorCenterL 0) (divisorCenterL 1) (divisorCenterL 2))+q:=by
    rw [hLX];exact hP
  obtain ⟨hL,hW,hR⟩:=divisorObs_exact_actual z 0 0 1 0 divisorCenterL q hq hP'
  have hL':divisorObsL z=divisorCenterL:=by
    rw [hL]
    funext i;fin_cases i <;> simp [divisorLPrimeCoords,divisorCenterL]
  have hW':divisorObsW z=![1,0]:=by
    rw [hW]
    funext i;fin_cases i <;> simp [divisorW0S,divisorW0X,divisorC]
  have hK:divisorObsK z=![0,1,0]:=by
    unfold divisorObsK bDivisorLprime
    change K_drop (prefixCoords z.1) (eplusPoly (divisorObsL z 0) (divisorObsL z 1) (divisorObsL z 2))=_
    rw [hL',hLX,hp]
    have h:(H_drop (prefixCoords divisorCenterPrefix)+X)*L0_drop (prefixCoords divisorCenterPrefix)-
        T_drop (prefixCoords divisorCenterPrefix)=X^5:=by
      unfold H_drop T_drop L0_drop PrefixParams.g PrefixParams.delta PrefixParams.eps
      norm_num [prefixCoords,divisorCenterPrefix,Q_poly,S_poly]
      ring
    unfold K_drop
    rw [h]
    funext i;fin_cases i <;> norm_num [pi8653_apply,coeff_X_pow,H_drop,prefixCoords,divisorCenterPrefix]
  refine ⟨hK,?_,?_,?_,?_⟩
  · unfold divisorObsA
    rw [pi8653_K0_sq,hp]
    funext i;fin_cases i <;> norm_num [prefixCoords,divisorCenterPrefix,PrefixParams.delta,PrefixParams.eps]
  · unfold divisorObsB
    rw [hL',hp]
    funext i;fin_cases i <;> norm_num [divisorQ2,prefixCoords,divisorCenterPrefix,divisorCenterL]
  · unfold divisorObsC
    rw [hL',hW',hp]
    funext i;fin_cases i <;> norm_num [divisorQ1Base,J_mat,Matrix.mulVec,dotProduct,
      Fin.sum_univ_three,prefixCoords,divisorCenterPrefix,divisorCenterL,PrefixParams.delta,PrefixParams.eps] <;> rfl
  · rw [hR]
    simp [divisorC]

/-- Actual local inverse convergence at the original B fourth-gate
crossing: any sequence of genuine fifth-factor programs approaching
the canonical sample must have rho,c→0. No latent boundedness assumption,
no D0≠0 condition on the sequence, and no alternative sample. -/
theorem divisorActualRhoC_tendsto (z:ℕ→DivisorFifthInput) (z0:DivisorFifthInput)
    (hz:Tendsto z atTop (𝓝 z0)) (hp:z0.1=divisorCenterPrefix)
    (q0:ℝ[X]) (hq0:q0∈V_sub (prefixCoords z0.1))
    (hP0:vecPoly32 z0.2=M_B_poly (prefixCoords z0.1) 0 (eplusPoly 0 1 0) X+q0)
    (ρ a s x:ℕ→ℝ) (l:ℕ→Fin 3→ℝ) (q:ℕ→ℝ[X])
    (hq:∀ n,q n∈V_sub (prefixCoords (z n).1))
    (hP:∀ n,vecPoly32 (z n).2=M_B_poly (prefixCoords (z n).1) (ρ n)
      (eplusPoly (a n) (s n) (x n)) (eplusPoly (l n 0) (l n 1) (l n 2))+q n):
    Tendsto ρ atTop (𝓝 0) ∧ Tendsto (fun n=>divisorC (ρ n) (a n) (l n)) atTop (𝓝 0) := by
  obtain ⟨hK0,hA0,hB0,hC0,hR0⟩:=divisorCenter_observations z0 hp q0 hq0 hP0
  obtain ⟨_,_,hR,hK⟩:=divisorObs_continuousAt z0
  obtain ⟨hA,hB,hC⟩:=divisorObsCoeffs_continuousAt z0
  have hk: Tendsto (fun n=>divisorObsK (z n)) atTop (𝓝 (![0,1,0]:Fin 3→ℝ)):=by
    rw [←hK0];exact hK.tendsto.comp hz
  have ha: Tendsto (fun n=>divisorObsA (z n)) atTop (𝓝 (![-1,0,0]:Fin 3→ℝ)):=by
    rw [←hA0];exact hA.tendsto.comp hz
  have hb: Tendsto (fun n=>divisorObsB (z n)) atTop (𝓝 (![0,2,2]:Fin 3→ℝ)):=by
    rw [←hB0];exact hB.tendsto.comp hz
  have hc: Tendsto (fun n=>divisorObsC (z n)) atTop (𝓝 (![-1,0,0]:Fin 3→ℝ)):=by
    rw [←hC0];exact hC.tendsto.comp hz
  have hr: Tendsto (fun n=>divisorObsResidual (z n)) atTop (𝓝 (0:Fin 3→ℝ)):=by
    rw [←hR0];exact hR.tendsto.comp hz
  have he (i:Fin 2) (n:ℕ):
      divisorObsResidual (z n) (Fin.castLE (by decide) i)=
       divisorC (ρ n) (a n) (l n)*divisorObsK (z n) (Fin.castLE (by decide) i)+
       divisorObsA (z n) (Fin.castLE (by decide) i)*(ρ n)^3+
       divisorObsB (z n) (Fin.castLE (by decide) i)*(ρ n)^2+
       divisorObsC (z n) (Fin.castLE (by decide) i)*ρ n:=by
    have hh:=congrFun (divisorObs_exact_actual (z n) (ρ n) (a n) (s n) (x n) (l n) (q n) (hq n) (hP n)).2.2 (Fin.castLE (by decide) i)
    fin_cases i
    · change divisorObsResidual (z n) 0 =
        divisorC (ρ n) (a n) (l n)*divisorObsK (z n) 0+
        (divisorC (ρ n) (a n) (l n)*ρ n)*0+
        (ρ n)^3*divisorObsA (z n) 0+(ρ n)^2*divisorObsB (z n) 0+
        ρ n*divisorObsC (z n) 0 at hh
      change divisorObsResidual (z n) 0 =
        divisorC (ρ n) (a n) (l n)*divisorObsK (z n) 0+
        divisorObsA (z n) 0*(ρ n)^3+divisorObsB (z n) 0*(ρ n)^2+
        divisorObsC (z n) 0*ρ n
      rw [hh]
      ring
    · change divisorObsResidual (z n) 1 =
        divisorC (ρ n) (a n) (l n)*divisorObsK (z n) 1+
        (divisorC (ρ n) (a n) (l n)*ρ n)*0+
        (ρ n)^3*divisorObsA (z n) 1+(ρ n)^2*divisorObsB (z n) 1+
        ρ n*divisorObsC (z n) 1 at hh
      change divisorObsResidual (z n) 1 =
        divisorC (ρ n) (a n) (l n)*divisorObsK (z n) 1+
        divisorObsA (z n) 1*(ρ n)^3+divisorObsB (z n) 1*(ρ n)^2+
        divisorObsC (z n) 1*ρ n
      rw [hh]
      ring
  have hf (f:ℕ→Fin 3→ℝ) (v:Fin 3→ℝ) (h:Tendsto f atTop (𝓝 v)) (i:Fin 3):
      Tendsto (fun n=>f n i) atTop (𝓝 (v i)):=
    (continuous_apply i).continuousAt.tendsto.comp h
  have h:=bDivisorResidualInverse_tendsto
    (fun n=>divisorObsK (z n) 0) (fun n=>divisorObsK (z n) 1)
    (fun n=>divisorObsA (z n) 0) (fun n=>divisorObsA (z n) 1)
    (fun n=>divisorObsB (z n) 0) (fun n=>divisorObsB (z n) 1)
    (fun n=>divisorObsC (z n) 0) (fun n=>divisorObsC (z n) 1)
    (fun n=>divisorObsResidual (z n) 0) (fun n=>divisorObsResidual (z n) 1)
    ρ (fun n=>divisorC (ρ n) (a n) (l n))
    0 1 (-1) 0 0 2 (-1) 0 0 0
    (by simpa using hf _ _ hk 0) (by simpa using hf _ _ hk 1)
    (by simpa using hf _ _ ha 0) (by simpa using hf _ _ ha 1)
    (by simpa using hf _ _ hb 0) (by simpa using hf _ _ hb 1)
    (by simpa using hf _ _ hc 0) (by simpa using hf _ _ hc 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simpa using hf _ _ hr 0) (by simpa using hf _ _ hr 1)
    (fun n=>he 0 n) (fun n=>he 1 n)
  exact h

#print axioms divisorActualRhoC_tendsto
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart3

-- Source BDivisorActualFifthConvergence
section PhysicalPart4
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Polynomial Set Matrix Filter Topology
noncomputable section
set_option maxHeartbeats 1000000

theorem continuous_divisorW1_coeff2 :
    Continuous (fun a:Fin 8→ℝ=>(W1_drop (prefixCoords a)).coeff 2) := by
  have h (p:PrefixParams):(W1_drop p).coeff 2=
      -p.B^2+2*p.B*p.f+p.d0^3-2*p.d0^2*p.h+p.d0*p.h^2-p.f^2+p.t6:=by
    unfold W1_drop S_poly
    rw [coeff_add,coeff_C_mul,coeff_C_mul]
    norm_num [coeff_X_pow,coeff_X]
  simp_rw [h]
  unfold prefixCoords
  fun_prop

theorem continuous_divisorW1_coeff1 :
    Continuous (fun a:Fin 8→ℝ=>(W1_drop (prefixCoords a)).coeff 1) := by
  have h (p:PrefixParams):(W1_drop p).coeff 1=
      -p.B*p.d0^2+4*p.B*p.d0*p.h-4*p.B*p.h^2-p.chi*p.d0+
        p.d0^2*p.f-3*p.d0*p.f*p.h+3*p.f*p.h^2+p.t5:=by
    unfold W1_drop S_poly
    rw [coeff_add,coeff_C_mul,coeff_C_mul]
    norm_num [coeff_X_pow,coeff_X]
  simp_rw [h]
  unfold prefixCoords
  fun_prop

/-- ALL original fifth-factor coefficients converge to the actual real
crossing sample on every approaching actual finite sequence. The prior
quantitative cubic theorem controls rho,c before reconstructing L,psi;
no latent raw-parameter compactness is assumed. -/
theorem divisorActualFifth_tendsto (z:ℕ→DivisorFifthInput) (z0:DivisorFifthInput)
    (hz:Tendsto z atTop (𝓝 z0)) (hp:z0.1=divisorCenterPrefix)
    (q0:ℝ[X]) (hq0:q0∈V_sub (prefixCoords z0.1))
    (hP0:vecPoly32 z0.2=M_B_poly (prefixCoords z0.1) 0 (eplusPoly 0 1 0) X+q0)
    (ρ a s x:ℕ→ℝ) (l:ℕ→Fin 3→ℝ) (q:ℕ→ℝ[X])
    (hq:∀ n,q n∈V_sub (prefixCoords (z n).1))
    (hP:∀ n,vecPoly32 (z n).2=M_B_poly (prefixCoords (z n).1) (ρ n)
      (eplusPoly (a n) (s n) (x n)) (eplusPoly (l n 0) (l n 1) (l n 2))+q n):
    Tendsto ρ atTop (𝓝 0) ∧ Tendsto a atTop (𝓝 0) ∧
      Tendsto s atTop (𝓝 1) ∧ Tendsto x atTop (𝓝 0) ∧ Tendsto l atTop (𝓝 divisorCenterL) := by
  obtain ⟨hρ,hc⟩:=divisorActualRhoC_tendsto z z0 hz hp q0 hq0 hP0 ρ a s x l q hq hP
  let p:=fun n=>prefixCoords (z n).1
  let c:=fun n=>divisorC (ρ n) (a n) (l n)
  have hprefix:Tendsto (fun n=>(z n).1) atTop (𝓝 divisorCenterPrefix):=by
    rw [←hp]
    exact continuous_fst.continuousAt.tendsto.comp hz
  have hpcoord (i:Fin 8):Tendsto (fun n=>(z n).1 i) atTop (𝓝 (divisorCenterPrefix i)):=
    (continuous_apply i).continuousAt.tendsto.comp hprefix
  have hδ:Tendsto (fun n=>(p n).delta) atTop (𝓝 0):=by
    simpa [p,prefixCoords,PrefixParams.delta,divisorCenterPrefix] using (hpcoord 3).sub (hpcoord 0)
  have hε:Tendsto (fun n=>(p n).eps) atTop (𝓝 0):=by
    simpa [p,prefixCoords,PrefixParams.eps,divisorCenterPrefix] using (hpcoord 4).sub (hpcoord 1)
  have hh:Tendsto (fun n=>(p n).h) atTop (𝓝 1):=by
    simpa [p,prefixCoords,divisorCenterPrefix] using hpcoord 0
  have hB:Tendsto (fun n=>(p n).B) atTop (𝓝 0):=by
    simpa [p,prefixCoords,divisorCenterPrefix] using hpcoord 1
  have hX:eplusPoly (divisorCenterL 0) (divisorCenterL 1) (divisorCenterL 2)=X:=by
    simp [divisorCenterL,eplusPoly]
  have hP0':vecPoly32 z0.2=M_B_poly (prefixCoords z0.1) 0 (eplusPoly 0 1 0)
      (eplusPoly (divisorCenterL 0) (divisorCenterL 1) (divisorCenterL 2))+q0:=by rw [hX];exact hP0
  obtain ⟨hL0,hW0,_⟩:=divisorObs_exact_actual z0 0 0 1 0 divisorCenterL q0 hq0 hP0'
  have hL0':divisorObsL z0=divisorCenterL:=by
    rw [hL0];funext i;fin_cases i <;> simp [divisorLPrimeCoords,divisorCenterL]
  have hW0':divisorObsW z0=![1,0]:=by
    rw [hW0];funext i;fin_cases i <;> simp [divisorW0S,divisorW0X,divisorC]
  obtain ⟨hl,hw,_,_⟩:=divisorObs_continuousAt z0
  have hlobs:Tendsto (fun n=>divisorObsL (z n)) atTop (𝓝 divisorCenterL):=by
    rw [←hL0'];exact hl.tendsto.comp hz
  have hwobs:Tendsto (fun n=>divisorObsW (z n)) atTop (𝓝 (![1,0]:Fin 2→ℝ)):=by
    rw [←hW0'];exact hw.tendsto.comp hz
  have hlc (i:Fin 3):Tendsto (fun n=>divisorLPrimeCoords (p n) (ρ n) (l n) i)
      atTop (𝓝 (divisorCenterL i)):=by
    have h:∀ n,divisorObsL (z n)=divisorLPrimeCoords (p n) (ρ n) (l n):=
      fun n=>(divisorObs_exact_actual (z n) (ρ n) (a n) (s n) (x n) (l n) (q n) (hq n) (hP n)).1
    have hh: Tendsto (fun n=>divisorObsL (z n) i) atTop (𝓝 (divisorCenterL i)):=
      (continuous_apply i).continuousAt.tendsto.comp hlobs
    simpa only [h] using hh
  have hwS:Tendsto (fun n=>divisorW0S (p n) (ρ n) (a n) (s n) (l n)) atTop (𝓝 1):=by
    have h:∀ n,divisorObsW (z n)=![divisorW0S (p n) (ρ n) (a n) (s n) (l n),divisorW0X (p n) (ρ n) (a n) (x n) (l n)]:=
      fun n=>(divisorObs_exact_actual (z n) (ρ n) (a n) (s n) (x n) (l n) (q n) (hq n) (hP n)).2.1
    have hh:Tendsto (fun n=>divisorObsW (z n) 0) atTop (𝓝 1):=
      (continuous_apply (0:Fin 2)).continuousAt.tendsto.comp hwobs
    apply hh.congr
    intro n
    rw [h]
    rfl
  have hwX:Tendsto (fun n=>divisorW0X (p n) (ρ n) (a n) (x n) (l n)) atTop (𝓝 0):=by
    have h:∀ n,divisorObsW (z n)=![divisorW0S (p n) (ρ n) (a n) (s n) (l n),divisorW0X (p n) (ρ n) (a n) (x n) (l n)]:=
      fun n=>(divisorObs_exact_actual (z n) (ρ n) (a n) (s n) (x n) (l n) (q n) (hq n) (hP n)).2.1
    have hh:Tendsto (fun n=>divisorObsW (z n) 1) atTop (𝓝 0):=
      (continuous_apply (1:Fin 2)).continuousAt.tendsto.comp hwobs
    apply hh.congr
    intro n
    rw [h]
    rfl
  have hl0:Tendsto (fun n=>l n 0) atTop (𝓝 0):=by
    have h:=(hlc 0).sub hρ
    change Tendsto _ atTop (𝓝 ((0:ℝ)-0)) at h
    rw [sub_zero] at h
    apply h.congr
    intro n
    change l n 0+ρ n-ρ n=l n 0
    ring
  have hl1:Tendsto (fun n=>l n 1) atTop (𝓝 0):=by
    have h:=(hlc 1).sub (hρ.mul (hh.sub hδ))
    simp only [divisorCenterL,Matrix.cons_val_one,zero_mul,sub_zero] at h
    apply h.congr
    intro n
    change l n 1+ρ n*((p n).h-(p n).delta)-ρ n*((p n).h-(p n).delta)=l n 1
    ring
  have hl2:Tendsto (fun n=>l n 2) atTop (𝓝 1):=by
    have h:=(hlc 2).sub (hρ.mul (hB.sub hε))
    simp only [divisorCenterL,Matrix.cons_val,zero_mul,sub_zero] at h
    apply h.congr
    intro n
    change l n 2+ρ n*((p n).B-(p n).eps)-ρ n*((p n).B-(p n).eps)=l n 2
    ring
  have ha:Tendsto a atTop (𝓝 0):=by
    have h:=hc.sub (hρ.mul hl0)
    simp only [mul_zero,sub_zero] at h
    apply h.congr
    intro n;unfold divisorC;ring
  have hW1S:=continuous_divisorW1_coeff2.continuousAt.tendsto.comp hprefix
  have hW1X:=continuous_divisorW1_coeff1.continuousAt.tendsto.comp hprefix
  have hs:Tendsto s atTop (𝓝 1):=by
    have h:=((hwS.add (hρ.mul hW1S)).add (hc.mul hδ)).sub (hρ.mul hl1)
    simp only [zero_mul,mul_zero,add_zero,sub_zero] at h
    apply h.congr
    intro n
    unfold divisorW0S
    simp only [Function.comp_apply]
    dsimp only [p]
    ring
  have hx:Tendsto x atTop (𝓝 0):=by
    have h:=((hwX.add (hρ.mul hW1X)).add (hc.mul hε)).sub (hρ.mul hl2)
    simp only [zero_mul,mul_zero,add_zero,sub_zero] at h
    apply h.congr
    intro n
    unfold divisorW0X
    simp only [Function.comp_apply]
    dsimp only [p]
    ring
  refine ⟨hρ,ha,hs,hx,?_⟩
  apply tendsto_pi_nhds.mpr
  intro i;fin_cases i
  · exact hl0
  · exact hl1
  · exact hl2

#print axioms divisorActualFifth_tendsto
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart4

-- Source BDivisorLastSample
section PhysicalPart5
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Polynomial
noncomputable section

/-- The exact last-product U kernel at the actual centered D0=0 bridge
sample: T=X¹²+X¹⁰, H=X⁸+X⁶, L=X, Y=S, W=Y+X. Does not assume
rank(V²)=17 or D0≠0. The old shifts are arbitrary. -/
theorem bDivisorLastSample_U_kernel (u : Fin 5→ℝ) (q:Fin 6→ℝ) (c:ℝ)
    (he:(C (u 0)*X+C (u 1)*X^2+C (u 2)*X^4+
      C (u 3)*bDivisorSampleH 0+C (u 4)*bDivisorSampleT 0)*
        (bDivisorSampleT 0+X^2+X)=
      C c*((bDivisorSampleT 0+X^2)*(bDivisorSampleH 0+X))+
      C (q 0)+C (q 1)*X+C (q 2)*X^2+C (q 3)*X^4+
        C (q 4)*bDivisorSampleH 0+C (q 5)*bDivisorSampleT 0) : u=0 := by
  have hL:(C (u 0)*X+C (u 1)*X^2+C (u 2)*X^4+
      C (u 3)*bDivisorSampleH 0+C (u 4)*bDivisorSampleT 0)*
        (bDivisorSampleT 0+X^2+X)=
    C (u 0)*X^13+C (u 0)*X^11+C (u 0)*X^3+C (u 0)*X^2+C (u 1)*X^14+C (u 1)*X^12+C (u 1)*X^4+C (u 1)*X^3+C (u 2)*X^16+C (u 2)*X^14+C (u 2)*X^6+C (u 2)*X^5+C (u 3)*X^20+C (u 3)*X^18+C (u 3)*X^10+C (u 3)*X^9+C (u 3)*X^18+C (u 3)*X^16+C (u 3)*X^8+C (u 3)*X^7+C (u 4)*X^24+C (u 4)*X^22+C (u 4)*X^14+C (u 4)*X^13+C (u 4)*X^22+C (u 4)*X^20+C (u 4)*X^12+C (u 4)*X^11 := by
    simp only [bDivisorSampleH,bDivisorSampleT,map_zero,zero_mul,add_zero]
    ring
  have hR:C c*((bDivisorSampleT 0+X^2)*(bDivisorSampleH 0+X))+
      C (q 0)+C (q 1)*X+C (q 2)*X^2+C (q 3)*X^4+
        C (q 4)*bDivisorSampleH 0+C (q 5)*bDivisorSampleT 0=
    C c*X^20+C c*X^18+C c*X^13+C c*X^18+C c*X^16+C c*X^11+C c*X^10+C c*X^8+C c*X^3+C (q 0)*X^0+C (q 1)*X^1+C (q 2)*X^2+C (q 3)*X^4+C (q 4)*X^8+C (q 4)*X^6+C (q 5)*X^12+C (q 5)*X^10 := by
    simp only [bDivisorSampleH,bDivisorSampleT,map_zero,zero_mul,add_zero]
    ring
  rw [hL,hR] at he
  have h24:=congrArg (fun P:ℝ[X]=>P.coeff 24) he
  have h20:=congrArg (fun P:ℝ[X]=>P.coeff 20) he
  have h16:=congrArg (fun P:ℝ[X]=>P.coeff 16) he
  have h14:=congrArg (fun P:ℝ[X]=>P.coeff 14) he
  have h13:=congrArg (fun P:ℝ[X]=>P.coeff 13) he
  have h9:=congrArg (fun P:ℝ[X]=>P.coeff 9) he
  simp only [coeff_add,coeff_C_mul,coeff_X_pow] at h24 h20 h16 h14 h13 h9
  norm_num at h24 h20 h16 h14 h13 h9
  have h4:u 4=0:=by linarith
  have h3:u 3=c:=by linarith
  have h2:u 2=0:=by linarith
  have h1:u 1=0:=by linarith
  have h0:u 0=c:=by linarith
  have hc:c=0:=by linarith
  funext i
  fin_cases i <;> simp [h0,h1,h2,h3,h4,hc]

#print axioms bDivisorLastSample_U_kernel
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart5

-- Source BDivisorActualURank
section PhysicalPart6
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Polynomial Set Matrix
noncomputable section
set_option maxHeartbeats 1000000

def divisorUCenterPrefix : Fin 8→ℝ := ![1,0,0,1,0,0,0,0]
def divisorUCenterL : Fin 3→ℝ := ![0,0,1]
def divisorCenterW : Fin 4→ℝ := ![1,1,0,0]

/-- The actual U-column matrix at the original real bridge point is
injective, using the previously verified explicit last-factor kernel.
No D0≠0 is used. This is the rank witness for a neighborhood of the
actual continuous last-factor readout. -/
theorem divisorCenter_UColumns_independent :
    let p:=prefixCoords divisorUCenterPrefix
    let M:=genFiniteM p 0 0 1 0 divisorUCenterL
    LinearIndependent ℝ (movingEdgeColumns (genSeamOldFrame p M)
      (genSeamUFrame p) (polyToE32 (T_drop p+genSeamW p divisorCenterW))) := by
  intro p M
  let G:=genSeamOldFrame p M
  let T:=T_drop p+genSeamW p divisorCenterW
  have hG:=genFiniteOldFrame_independent p M (genFiniteM_cap p 0 0 1 0 divisorUCenterL).2
  have hTcap:HasCap 12 T:=hasCap_add (hasCap_T p) (hasCap_mono (by decide) (genSeamW_cap p divisorCenterW))
  rw [Fintype.linearIndependent_iff]
  intro u hu
  have he:=edgeCompVec_ann_mul G (genSeamUFrame p) (polyToE32 T) u
  rw [genSeamUFrame_eq,vecProd32_poly _ _ (hasCap_mono (by decide) hTcap)
    (hasCap_mono (by decide) (genSeamU_cap p u))] at he
  change edgeCompVec (movingEdgeColumns G (genSeamUFrame p) (polyToE32 T)) u=0 at hu
  rw [hu] at he
  obtain ⟨c,q,hq,hqeq⟩:=genSeamOldFrame_repr p M _ ((gramAnn_ker_iff hG _).mp he)
  have hEq:=polyToE32_inj_cap32 (hasCap_mono (by decide) (hasCap_mul hTcap (genSeamU_cap p u)))
    (hasCap_add (hasCap_mono (by decide) (hasCap_C_mul _ (genFiniteM_cap p 0 0 1 0 divisorUCenterL).1))
      (hasCap_mono (by decide) (mem_V_sub_props p hq).1)) hqeq
  rw [mul_comm] at hEq
  have hH:H_drop p=bDivisorSampleH 0:=by
    simp [p,prefixCoords,divisorUCenterPrefix,H_drop,bDivisorSampleH]
  have hT:T_drop p=bDivisorSampleT 0:=by
    simp [p,prefixCoords,divisorUCenterPrefix,T_drop,bDivisorSampleT,PrefixParams.g,PrefixParams.delta,PrefixParams.eps]
  have hM:M=(bDivisorSampleT 0+X^2)*(bDivisorSampleH 0+X):=by
    unfold M genFiniteM M_B_poly
    rw [hH,hT]
    simp [eplusPoly,S_poly,divisorUCenterL]
  have hW:T=bDivisorSampleT 0+X^2+X:=by
    unfold T
    rw [hT]
    simp [genSeamW,eplusPoly,S_poly,divisorCenterW]
    ring
  obtain ⟨a,ha⟩:=(Submodule.mem_span_range_iff_exists_fun ℝ).mp hq
  have hq':q=C (a 0)+C (a 1)*X+C (a 2)*X^2+C (a 3)*X^4+
      C (a 4)*bDivisorSampleH 0+C (a 5)*bDivisorSampleT 0:=by
    rw [←ha,Fin.sum_univ_six]
    simp [vBasis,smul_eq_C_mul,Q_poly,S_poly,hH,hT]
  change genSeamU p u*T=C c*M+q at hEq
  rw [hM,hW,hq'] at hEq
  have hU:genSeamU p u=C (u 0)*X+C (u 1)*X^2+C (u 2)*X^4+
      C (u 3)*bDivisorSampleH 0+C (u 4)*bDivisorSampleT 0:=by
    unfold genSeamU eplusPoly Q_poly S_poly
    rw [hH,hT]
    ring
  rw [hU] at hEq
  have hu0:=bDivisorLastSample_U_kernel u a c (by simpa only [add_assoc] using hEq)
  intro i;exact congrFun hu0 i

#print axioms divisorCenter_UColumns_independent
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart6

-- Source BDivisorActualProjectionFifth
section PhysicalPart7
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Polynomial Matrix Filter Topology
noncomputable section
set_option maxHeartbeats 800000

/-- Original actual centered literal B family at the true transversal
fourth-gate divisor point (the verified bridge sample). -/
def divisorRealCenter : Mat33 :=
  divisorFiniteProj (prefixCoords divisorCenterPrefix) 0 0 1 0 divisorCenterL 0 divisorCenterW

theorem divisorCenter_prefixVec :
    ![(prefixCoords divisorCenterPrefix).h,(prefixCoords divisorCenterPrefix).B,
      (prefixCoords divisorCenterPrefix).chi,(prefixCoords divisorCenterPrefix).d0,
      (prefixCoords divisorCenterPrefix).f,(prefixCoords divisorCenterPrefix).t6,
      (prefixCoords divisorCenterPrefix).t5,(prefixCoords divisorCenterPrefix).t3]=divisorCenterPrefix := by
  funext i;fin_cases i <;> rfl

theorem divisorLiteral_prefixVec (p:Fin 8→ℝ) :
    ![(prefixCoords p).h,(prefixCoords p).B,(prefixCoords p).chi,(prefixCoords p).d0,
      (prefixCoords p).f,(prefixCoords p).t6,(prefixCoords p).t5,(prefixCoords p).t3]=p := by
  funext i;fin_cases i <;> rfl

theorem divisorLiteral_prefix_actual (p:Fin 8→ℝ) (ρ a s x:ℝ)
    (l:Fin 3→ℝ) (u:Fin 5→ℝ) (w:Fin 4→ℝ):
    bProjectorPrefixCoords (divisorFiniteProj (prefixCoords p) ρ a s x l u w)=p := by
  rw [(divisorFinite_prefix_readout (prefixCoords p) ρ a s x l u w).2,divisorLiteral_prefixVec]

/-- For the actual original projector, the canonical fifth polynomial
has precisely the true literal fifth plus a V correction. Its cap is
the original degree20, so the vector inverse is exact. -/
theorem divisorLiteral_fifth_actual (p:Fin 8→ℝ) (ρ a s x:ℝ)
    (l:Fin 3→ℝ) (u:Fin 5→ℝ) (w:Fin 4→ℝ):
    ∃ q∈V_sub (prefixCoords p),
      vecPoly32 (bCanonicalBasis (divisorFiniteProj (prefixCoords p) ρ a s x l u w) 6)=
        M_B_poly (prefixCoords p) ρ (eplusPoly a s x) (eplusPoly (l 0) (l 1) (l 2))+q:=by
  obtain ⟨q,hq,hqeq⟩:=divisorFinite_original_fifth (prefixCoords p) ρ a s x l u w
  refine ⟨q,hq,?_⟩
  change vecPoly32 (pivotReadBasis8 (shapePiv8 .product20)
    (divisorFiniteProj (prefixCoords p) ρ a s x l u w) 6)=_
  rw [hqeq,vecPoly32_polyToE32]
  · rfl
  · exact hasCap_add (hasCap_mono (by decide : 20≤32) (genFiniteM_cap (prefixCoords p) ρ a s x l).1)
      (hasCap_mono (by decide : 12≤32) (mem_V_sub_props (prefixCoords p) hq).1)

/-- Actual projectors approaching the real divisor center force the entire
original prefix and fifth factor to converge to their true raw values.
This is a consumer of the actual canonical columns, not a convergence
assumption on latent program variables. The last coordinates are handled
by the original W/U moving-column inverses. -/
theorem divisorActualProjectionFifth_tendsto
    (p:ℕ→Fin 8→ℝ) (ρ a s x:ℕ→ℝ) (l:ℕ→Fin 3→ℝ)
    (u:ℕ→Fin 5→ℝ) (w:ℕ→Fin 4→ℝ)
    (hP:Tendsto (fun n=>divisorFiniteProj (prefixCoords (p n)) (ρ n) (a n) (s n) (x n) (l n) (u n) (w n))
      atTop (𝓝 divisorRealCenter)):
    Tendsto p atTop (𝓝 divisorCenterPrefix) ∧ Tendsto ρ atTop (𝓝 0) ∧
      Tendsto a atTop (𝓝 0) ∧ Tendsto s atTop (𝓝 1) ∧
      Tendsto x atTop (𝓝 0) ∧ Tendsto l atTop (𝓝 divisorCenterL) := by
  let P:ℕ→Mat33:=fun n=>divisorFiniteProj (prefixCoords (p n)) (ρ n) (a n) (s n) (x n) (l n) (u n) (w n)
  have hPiv:(pivotBlock8 (shapePiv8 .product20) divisorRealCenter).det≠0:=
    divisorFiniteProj_pivotDet (prefixCoords divisorCenterPrefix) 0 0 1 0 divisorCenterL 0 divisorCenterW
  have hcenter:bProjectorPrefixCoords divisorRealCenter=divisorCenterPrefix:=
    divisorLiteral_prefix_actual divisorCenterPrefix 0 0 1 0 divisorCenterL 0 divisorCenterW
  have hp':Tendsto (fun n=>bProjectorPrefixCoords (P n)) atTop (𝓝 divisorCenterPrefix):=by
    rw [←hcenter]
    exact (bProjectorPrefixCoords_continuousAt hPiv).tendsto.comp hP
  have hp:Tendsto p atTop (𝓝 divisorCenterPrefix):=
    hp'.congr fun n=>divisorLiteral_prefix_actual (p n) (ρ n) (a n) (s n) (x n) (l n) (u n) (w n)
  let z:ℕ→DivisorFifthInput:=fun n=>(p n,bCanonicalBasis (P n) 6)
  let z0:DivisorFifthInput:=(divisorCenterPrefix,bCanonicalBasis divisorRealCenter 6)
  have hb:Tendsto (fun n=>bCanonicalBasis (P n) 6) atTop (𝓝 (bCanonicalBasis divisorRealCenter 6)):=
    ((continuous_apply (6:Fin 8)).continuousAt.comp (bCanonicalBasis_continuousAt hPiv)).tendsto.comp hP
  have hz:Tendsto z atTop (𝓝 z0):=hp.prodMk_nhds hb
  choose q hq hqeq using fun n=>divisorLiteral_fifth_actual (p n) (ρ n) (a n) (s n) (x n) (l n) (u n) (w n)
  obtain ⟨q0,hq0,hq0eq⟩:=divisorLiteral_fifth_actual divisorCenterPrefix 0 0 1 0 divisorCenterL 0 divisorCenterW
  have hLX:eplusPoly (divisorCenterL 0) (divisorCenterL 1) (divisorCenterL 2)=X:=by
    simp [divisorCenterL,eplusPoly]
  rw [hLX] at hq0eq
  exact ⟨hp,divisorActualFifth_tendsto z z0 hz rfl q0 hq0 hq0eq ρ a s x l q hq hqeq⟩

#print axioms divisorActualProjectionFifth_tendsto
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart7
