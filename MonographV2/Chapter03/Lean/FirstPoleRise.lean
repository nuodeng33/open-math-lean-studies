import FirstPoleJets

/-! First odd coefficient of the actual division. Only odd positions
of the reversed polynomials up to depth nine are needed. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 24000

variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
  {v : Valuation K Γ} {u : Γ}

theorem first_odd_step {k : ℕ} (hu : 0 < u) (three : v 3=1) (hk : k%2=1)
    (T V W L P O Y : K[X]) (hT : T=L+V*W) (hY : O+T*P+T*T*V=Y)
    (t0 : T.coeff 0=1) (v0 : V.coeff 0=1) (w0 : W.coeff 0=1) (p0 : P.coeff 0=0)
    (ht : (parityGrade v u).Good T) (hv : (parityGrade v u).Good V)
    (hw : (parityGrade v u).Good W) (hp : (parityGrade v u).Good P)
    (et : early v u k T) (ev : early v u k V)
    (ew : early v u k W) (ep : early v u k P)
    (hy : v (Y.coeff k)<u) (ho : O.coeff k=0) (wl : v (W.coeff k)<u)
    (lp : v (L.coeff k-P.coeff k)<u) (vp : V.coeff k=0 ∨ P.coeff k=0) :
    v (T.coeff k)<u ∧ v (V.coeff k)<u ∧ v (P.coeff k)<u := by
  have bt (i) := (ht i).1
  have bv (i) := (hv i).1
  have bw (i) := (hw i).1
  have bp (i) := (hp i).1
  have t2 := (parityGrade v u).good_mul ht ht
  have a := first_product hu bv bw ev ew hk
  have b := first_product hu bt bp et ep hk
  have c := first_product hu bt bt et et hk
  have d := first_product hu (fun i => (t2 i).1) bv (early_mul hu bt bt et et) ev hk
  have e0 : (T*T).coeff 0=1 := by rw [mul_coeff_zero,t0,mul_one]
  rw [w0,v0,mul_one,one_mul] at a
  rw [t0,p0,mul_zero,sub_zero,one_mul] at b
  rw [t0,mul_one,one_mul] at c
  rw [e0,v0,mul_one,one_mul] at d
  have tlinear : v (T.coeff k-V.coeff k-P.coeff k)<u := by
    have he : T.coeff k=L.coeff k+(V*W).coeff k := by rw [hT,coeff_add]
    have hz : T.coeff k-V.coeff k-P.coeff k =
        (L.coeff k-P.coeff k)+((V*W).coeff k-V.coeff k-W.coeff k+W.coeff k) := by
      rw [he];ring
    rw [hz]
    exact v.map_add_lt lp (v.map_add_lt a wl)
  have ylinear : v (2*T.coeff k+V.coeff k+P.coeff k)<u := by
    have he : (T*P).coeff k+(T*T*V).coeff k=Y.coeff k := by
      rw [←hY,coeff_add,coeff_add,ho,zero_add]
    have hz : 2*T.coeff k+V.coeff k+P.coeff k =
        Y.coeff k-((T*P).coeff k-P.coeff k)-
          (((T*T).coeff k-T.coeff k-T.coeff k) +
          ((T*T*V).coeff k-(T*T).coeff k-V.coeff k)) := by
      rw [←he];ring
    rw [hz]
    exact v.map_sub_lt (v.map_sub_lt hy b) (v.map_add_lt c d)
  have t : v (T.coeff k)<u := by
    have eq : 3*T.coeff k=(2*T.coeff k+V.coeff k+P.coeff k)+(T.coeff k-V.coeff k-P.coeff k) := by ring
    have r := v.map_add_lt ylinear tlinear
    rwa [←eq,map_mul,three,one_mul] at r
  have vp' : v (V.coeff k+P.coeff k)<u := by
    rw [show V.coeff k+P.coeff k=T.coeff k-(T.coeff k-V.coeff k-P.coeff k) by ring]
    exact v.map_sub_lt t tlinear
  refine ⟨t,?_⟩
  rcases vp with a|a
  · rw [a,zero_add] at vp'
    exact ⟨by rw [a,map_zero];exact hu,vp'⟩
  · rw [a,add_zero] at vp'
    exact ⟨vp',by rw [a,map_zero];exact hu⟩

#print axioms first_odd_step
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
