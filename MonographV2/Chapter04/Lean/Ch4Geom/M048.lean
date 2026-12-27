module
public import Ch4Geom.M047

-- Source DropUnion.AActualHalfDifference
section PhysicalPart1
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section
def aHalfKCentered (u:Fin 25→ℝ) : ℝ[X] :=
  aN (bCenteredPrefix u) 1 (bCenterT8 u+u 14+1)
    (eplusPoly (bCenterT4 u+(u 14+1)*bCenteredH4 u)
      (bCenterT2 u+(u 14+1)*bCenteredH2 u)
      (bCenterT1 u+(u 14+1)*bCenteredH1 u))

lemma aHalfK_centered_shift (u:Fin 25→ℝ) :
    (aLowShift u (aEdgeK u)).comp (X+C (bCenter u)) =
      aHalfKCentered u+C (bCenterT0 u+(u 14+1)*bCenteredH0 u) := by
  have sum (H T : ℝ[X]) (j h4 h2 h1 h0 t8 t4 t2 t1 t0 : ℝ) :
      C (j+1)*(H+C h4*Q_poly+C h2*S_poly+C h1*X+C h0)+
        (T+C t8*H+C t4*Q_poly+C t2*S_poly+C t1*X+C t0) =
      C 1*T+C (t8+j+1)*H+
        (C (t4+(j+1)*h4)*Q_poly+C (t2+(j+1)*h2)*S_poly+C (t1+(j+1)*h1)*X)+
        C (t0+(j+1)*h0) := by
    simp only [map_add,map_mul,map_one]
    ring
  have h : normH .square16 u=nb u 4 := bNorm_common_poly .square16 u 4 (by decide)
  have t : normT .square16 u=nb u 5 := bNorm_common_poly .square16 u 5 (by decide)
  unfold aLowShift aEdgeK
  change (C 0*normX .square16 u+C 0*normS .square16 u+C 0*normQ .square16 u+
    C (u 14+1)*normH .square16 u+C 1*normT .square16 u).comp (X+C (bCenter u)) = _
  simp only [map_zero,map_one,zero_mul,add_zero,zero_add,one_mul,add_comp,mul_comp,C_comp]
  rw [h,t,bCenter_octic,bCenter_dodecic]
  unfold aHalfKCentered aN eplusPoly
  exact sum (H_drop (bCenteredPrefix u)) (T_drop (bCenteredPrefix u)) (u 14)
    (bCenteredH4 u) (bCenteredH2 u) (bCenteredH1 u) (bCenteredH0 u)
    (bCenterT8 u) (bCenterT4 u) (bCenterT2 u) (bCenterT1 u) (bCenterT0 u)

lemma aHalf_difference (u:Fin 25→ℝ) (v:Fin 5→ℝ) (τ:ℝ) :
    aActualDifference (aHalfNorm u v (aEdgeK u) τ)=
      C (Real.sqrt τ)*aHalfKCentered u+C ((Real.sqrt τ)⁻¹)*X := by
  let w := aHalfNorm u v (aEdgeK u) τ
  have same (p : Fin 5 → ℝ) : aLowShift w p=aLowShift u p := by
    have hx : normX .square16 w=normX .square16 u :=
      aHalfNorm_first7 u v (aEdgeK u) τ 1 (by decide)
    have hs : normS .square16 w=normS .square16 u :=
      aHalfNorm_first7 u v (aEdgeK u) τ 2 (by decide)
    have hq : normQ .square16 w=normQ .square16 u :=
      aHalfNorm_first7 u v (aEdgeK u) τ 3 (by decide)
    have hh : normH .square16 w=normH .square16 u :=
      aHalfNorm_first7 u v (aEdgeK u) τ 4 (by decide)
    have ht : normT .square16 w=normT .square16 u :=
      aHalfNorm_first7 u v (aEdgeK u) τ 5 (by decide)
    rw [aLowShift,aLowShift,hx,hs,hq,hh,ht]
  have hvl : (![w 15,w 16,w 17,w 18,w 19]:Fin 5→ℝ)=v+aNcoeff (aEdgeK u) τ := by
    funext i
    fin_cases i <;> rfl
  have hvr : (![w 20,w 21,w 22,w 23,w 24]:Fin 5→ℝ)=v-aNcoeff (aEdgeK u) τ := by
    funext i
    fin_cases i <;> rfl
  have drop (P M D R:ℝ[X]) :
      C (1/2:ℝ)*(((P+(D+R)-M)-C ((P+(D+R)-M).coeff 0))-
        ((P+(D-R)-M)-C ((P+(D-R)-M).coeff 0)))=R-C (R.coeff 0) := by
    simp only [coeff_add,coeff_sub,map_sub,map_add]
    have hc : C (1/2:ℝ)*C 2=(1:ℝ[X]) := by rw [←map_mul];norm_num
    calc
      _=(C (1/2:ℝ)*C 2)*(R-C (R.coeff 0)) := by
        rw [show (C (2:ℝ):ℝ[X])=2 by rw [show (2:ℝ)=1+1 by norm_num,map_add,map_one];ring]
        ring
      _=_ := by rw [hc,one_mul]
  have center (K:ℝ[X]) (a b d e:ℝ) (h:K.coeff 0=0) :
      (C a*(K+C d)+C b*(X+C e))-C ((C a*(K+C d)+C b*(X+C e)).coeff 0)=C a*K+C b*X := by
    simp only [coeff_add,coeff_C_mul,coeff_X_zero,coeff_C_zero,h,zero_add,map_add,map_mul]
    ring
  have hK : (aHalfKCentered u).coeff 0=0 := by
    unfold aHalfKCentered aN eplusPoly H_drop T_drop Q_poly S_poly
    simp [coeff_X_pow]
  have hc : bCenter w=bCenter u := rfl
  change aActualDifference w=_
  unfold aActualDifference
  dsimp only
  rw [hvl,hvr,hc,same,same,aLowShift_add,aLowShift_sub,add_comp,sub_comp,drop,
    aLowShift_ncoeff,add_comp,mul_comp,mul_comp,C_comp,C_comp,aHalfK_centered_shift,X_comp]
  exact center _ _ _ _ _ hK


#print axioms aHalf_difference
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart1
