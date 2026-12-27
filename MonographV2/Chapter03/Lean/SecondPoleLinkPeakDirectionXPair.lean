import SecondPoleLinkPeakDirectionDeterminant
import SecondPoleLinkPeakDirectionPins

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
open MultiplicationBudget.BReflection MF25.ReflectionSixthPacket.RatJet
open MultiplicationBudget.BReflection.Balanced (Term Codes evalTerms termEval decode key_prod)
noncomputable section
set_option maxHeartbeats 30000000
set_option maxRecDepth 65000

open IsLocalRing
section
variable {K F Γ Δ : Type} [Field K] [Field F] [Algebra K F]
    [LinearOrderedCommGroupWithZero Γ] [LinearOrderedCommGroupWithZero Δ]
    {V : Valuation K Γ} {W : Valuation F Δ} [V.HasExtension W]
    {A L : K} {z : Fin 11→K} {i : Fin 3} {j : Option (Fin 3)} {o : Fin 4}

theorem axis_map {n : ℕ} {x : Fin n→K} {k : Fin n} (h : Axis V x k) :
    Axis W (algebraMap K F ∘ x) k := by
  refine ⟨?_,fun t ht=>(Valuation.HasExtension.val_map_lt_one_iff V W _).mpr (h.prior t ht)⟩
  rw [Function.comp_apply,h.one,map_one]

theorem Chart.mapUp (p : Chart V A L z i j o) :
    Chart W (algebraMap K F A) (algebraMap K F L) (algebraMap K F ∘ z) i j o := by
  let f := algebraMap K F
  have mm : mid (f A) (f ∘ z)=f ∘ mid A z := by funext t;fin_cases t <;> rfl
  have tt : top (f ∘ z)=f ∘ top z := by funext t;fin_cases t <;> rfl
  have oo : odd (f ∘ z)=f ∘ odd z := by funext t;fin_cases t <;> rfl
  refine ⟨(map_ne_zero_iff f f.injective).mpr p.a0,
    (map_ne_zero_iff f f.injective).mpr p.l0,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [mm]
    exact fun t=>(Valuation.HasExtension.val_map_le_one_iff V W _).mpr (p.midBound t)
  · exact fun t u c=>(Valuation.HasExtension.val_map_le_one_iff V W _).mpr (p.bound t u c)
  · rw [mm]
    exact axis_map p.md
  · cases j with
    | none => exact (congrArg f (show L=1 from p.tp)).trans (map_one f)
    | some k =>
      refine ⟨(Valuation.HasExtension.val_map_lt_one_iff V W _).mpr p.tp.1,?_⟩
      rw [tt]
      exact axis_map p.tp.2
  · rw [oo]
    exact axis_map p.od
  · intro t
    have h := congrArg f (p.eq t)
    simp only [liftRow,liftTerm,map_list_sum,List.map_map,Function.comp_def,map_mul,
      map_pow,Balanced.termEval_map,map_zero] at h
    exact h
  have h := Tests.mapUp V W p.tests
  rw [map_mul,map_pow,map_div₀,map_mul] at h
  exact h

#print axioms axis_map
#print axioms Chart.mapUp
end

theorem Sector.elim_closed (h : Sector)
    (reject : ∀ {K Γ : Type} [Field K] [CharZero K] [IsAlgClosed K]
      [LinearOrderedCommGroupWithZero Γ] (V : Valuation K Γ)
      [CharP (ResidueField V.valuationSubring) 31] (A L : K) (z : Fin 11→K)
      (i : Fin 3) (j : Option (Fin 3)) (o : Fin 4), Chart V A L z i j o → False) : False := by
  cases h with
  | @atChart K Γ _ _ _ v hc a l z i j o p =>
    let F := AlgebraicClosure K
    obtain ⟨U,hu⟩ := extend_place v F
    let W := U.valuation
    let _ : v.HasExtension W := hu
    let _ : CharP (ResidueField v.valuationSubring) 31 := hc
    let _ : CharP (ResidueField W.valuationSubring) 31 :=
      charP_of_injective_ringHom (algebraMap (ResidueField v.valuationSubring)
        (ResidueField W.valuationSubring)).injective 31
    exact reject W _ _ _ i j o (p.mapUp (W:=W))

#print axioms Sector.elim_closed

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31


/- The same determinant settles the entire 2310b corner and forces x to
vanish on both 2000w and 2010w, even if u has a pole. -/
namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
open MultiplicationBudget.BReflection MF25.ReflectionSixthPacket.RatJet
open MultiplicationBudget.BReflection.Balanced (Term Codes evalTerms termEval decode key_prod)
noncomputable section
set_option maxHeartbeats 30000000
set_option maxRecDepth 65000

open IsLocalRing
open MultiplicationBudget.BReflection.Balanced (ground ground_one ground_small ground_lift poleDiv pole_bounds)

variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {V : Valuation K Γ} {A L : K} {z : Fin 11→K}
    {j : Option (Fin 3)} {o : Fin 4}

theorem Chart.det_zero (p : Chart V A L z 2 j o) :
    detX 0 (ground V L) (picture V z)=0 := by
  let R := V.valuationSubring
  let U := poleDiv V (z 4)
  let C := poleDiv V (z 6)
  have allb (i : Fin 11) : V (clearVec U C z i)≤1 := by
    fin_cases i
    · exact p.bound 0 (by decide) (by decide)
    · exact p.bound 1 (by decide) (by decide)
    · exact p.bound 2 (by decide) (by decide)
    · exact p.bound 3 (by decide) (by decide)
    · exact (pole_bounds V _).2.1
    · exact p.bound 5 (by decide) (by decide)
    · exact (pole_bounds V _).2.1
    · exact p.bound 7 (by decide) (by decide)
    · exact p.bound 8 (by decide) (by decide)
    · exact p.bound 9 (by decide) (by decide)
    exact p.bound 10 (by decide) (by decide)
  have hl : V L≤1 := by
    cases j with
    | none => rw [show L=1 from p.tp,map_one]
    | some k => exact p.tp.1.le
  let y : Fin 11→R := fun i=>⟨clearVec U C z i,allb i⟩
  let a : R := ⟨A,p.midBound 0⟩
  let l : R := ⟨L,hl⟩
  have d : detX a l y=0 := by
    apply R.subtype_injective
    rw [map_zero,detX_map]
    exact detX_zero A L z p.eq
  have e : residue R ∘ y=picture V z := funext fun i=>(ground_lift V (y i)).symm
  have av : residue R a=0 :=
    (ground_lift V a).symm.trans (ground_small V (p.md.prior 0 (by decide)))
  have lv : residue R l=ground V L := (ground_lift V l).symm
  have k := congrArg (residue R) d
  rw [detX_map,av,lv,e,map_zero] at k
  exact k

variable [CharP (ResidueField V.valuationSubring) 31]

theorem Chart.s_zero (p : Chart V A L z 2 j o)
    (hd : picture V z 0=0) (hg : picture V z 9=0) (hb : picture V z 8≠0) :
    picture V z 1=0 := by
  apply no_detX _ _ hd _ hg hb _ p.det_zero
  · rw [picture_at z 2 (by decide) (by decide)]
    exact ground_small V (p.md.prior 1 (by decide))
  rw [picture_at z 5 (by decide) (by decide),show z 5=1 from p.md.one,ground_one]
  exact one_ne_zero

theorem Chart.no_2310b (p : Chart V A L z 2 (some 1) 1)
    (hd : picture V z 0=0) (hg : picture V z 9=0) : False := by
  have hb : picture V z 8≠0 := by
    rw [picture_at z 8 (by decide) (by decide),show z 8=1 from p.od.one,ground_one]
    exact one_ne_zero
  have hx := p.s_zero hd hg hb
  rw [picture_at z 1 (by decide) (by decide),show z 1=1 from p.tp.2.one,ground_one] at hx
  exact one_ne_zero hx

theorem Chart.zero_20 (p : Chart V A L z 2 none 0)
    (hd : picture V z 0=0) (hg : picture V z 9=0) (hb : picture V z 8=9) :
    picture V z 1=0 :=
  p.s_zero hd hg (by
    rw [hb]
    intro e
    exact (by decide : ¬(31:ℕ)∣9)
      ((CharP.cast_eq_zero_iff (ResidueField V.valuationSubring) 31 9).mp e))

#print axioms Chart.det_zero
#print axioms Chart.s_zero
#print axioms Chart.no_2310b
#print axioms Chart.zero_20

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31


/- Exact reduction of the first five equations at the 0300b exceptional
face. All five formulas are read from the actual integer coefficient table. -/
namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
open MultiplicationBudget.BReflection MF25.ReflectionSixthPacket.RatJet
open MultiplicationBudget.BReflection.Balanced (Term Codes evalTerms termEval decode key_prod)
noncomputable section
set_option maxHeartbeats 30000000
set_option maxRecDepth 65000

open IsLocalRing
open MultiplicationBudget.BReflection.Balanced (ground ground_lift ground_small)


section
variable {K : Type} [Field K] [CharP K 31]

def xFront (j : Fin 11) := (face (Key.mode ⟨0,some 1,false,false,1⟩) j).map (powerTerm j)

omit [CharP K 31] in
theorem x_front (z : Fin 11→K) (h : Marked ⟨0,some 1,false,false,1⟩ z) (j : Fin 11) :
    ((xFront j).map (powerValue 1 1 z)).sum=0 := by
  refine Eq.trans ?_ (h.system j)
  rw [xFront,List.map_map,evalTerms]
  congr 1
  apply List.map_congr_left
  intro t _
  rw [Balanced.termEval_explicit]
  simp only [Function.comp_apply,powerValue,powerTerm,one_pow,one_mul]

#print axioms xFront
#print axioms x_front

theorem x_equations (z : Fin 11→K) (h : Marked ⟨0,some 1,false,false,1⟩ z)
    (hd : z 0=0) (ht : z 3=0) (hc : z 6=0) :
    z 2*z 9= -1 ∧ z 2*z 4+12*z 2-z 5-8=0 ∧ z 4*z 9+12*z 9-z 10-8=0 ∧
    3*z 2*z 4+22*z 2*z 9+2*z 2+3*z 4*z 9+2*z 4+5*z 5+2*z 9+5*z 10+9=0 ∧
    z 5*z 10=0 := by
  have h31 : (31:K)=0 := by simpa using CharP.cast_eq_zero K 31
  have hx : z 1=1 := h.place 1
  have hw : z 7=0 := h.place 7
  have hb : z 8=1 := h.place 8
  refine ⟨?_,?_,?_,?_,?_⟩
  · have q := x_front z h 0
    have r : xFront 0=[
      ⟨12960,3,0,1,0,0,0,0,0,0,1,0,0,0⟩,
      ⟨6480,3,0,0,1,0,0,0,0,0,1,0,0,0⟩,
      ⟨-311040,1,0,2,0,0,0,0,0,0,0,1,0,0⟩,
      ⟨-311040,1,0,1,1,0,0,0,0,0,0,1,0,0⟩,
      ⟨-51840,1,0,0,2,0,0,0,0,0,0,1,0,0⟩,
      ⟨1728,0,0,0,0,1,0,0,0,0,0,0,1,0⟩] := by decide +kernel
    rw [r] at q
    norm_num [powerValue,hd,ht,hc,hx,hw,hb] at q
    linear_combination (-4)*q+(-6689+223*z 2*z 9)*h31
  · have q := x_front z h 1
    have r : xFront 1=[
      ⟨-103680,1,0,3,0,0,0,0,0,0,0,0,0,0⟩,
      ⟨-155520,1,0,2,1,0,0,0,0,0,0,0,0,0⟩,
      ⟨-103680,1,0,1,2,0,0,0,0,0,0,0,0,0⟩,
      ⟨-20736,1,0,0,3,0,0,0,0,0,0,0,0,0⟩,
      ⟨5184,0,0,2,0,1,0,0,0,0,0,0,0,0⟩,
      ⟨12960,0,0,1,1,1,0,0,0,0,0,0,0,0⟩,
      ⟨4320,0,0,0,2,1,0,0,0,0,0,0,0,0⟩,
      ⟨2592,0,0,0,0,1,0,1,0,0,0,0,0,0⟩,
      ⟨-2592,0,0,0,1,0,0,0,1,0,0,0,0,0⟩] := by decide +kernel
    rw [r] at q
    norm_num [powerValue,hd,ht,hc,hx,hw,hb] at q
    linear_combination (-13)*q+(-8696+1812*z 2+1087*z 2*z 4-1087*z 5)*h31
  · have q := x_front z h 2
    have r : xFront 2=[
      ⟨19440,2,0,2,0,0,0,0,0,0,1,0,0,0⟩,
      ⟨19440,2,0,1,1,0,0,0,0,0,1,0,0,0⟩,
      ⟨6480,2,0,0,2,0,0,0,0,0,1,0,0,0⟩,
      ⟨-108,0,0,0,0,2,0,0,0,0,1,0,0,0⟩,
      ⟨-103680,0,0,3,0,0,0,0,0,0,0,1,0,0⟩,
      ⟨-155520,0,0,2,1,0,0,0,0,0,0,1,0,0⟩,
      ⟨-103680,0,0,1,2,0,0,0,0,0,0,1,0,0⟩,
      ⟨-20736,0,0,0,3,0,0,0,0,0,0,1,0,0⟩,
      ⟨5184,0,0,2,0,0,0,0,0,0,0,0,1,0⟩,
      ⟨12960,0,0,1,1,0,0,0,0,0,0,0,1,0⟩,
      ⟨4320,0,0,0,2,0,0,0,0,0,0,0,1,0⟩,
      ⟨2592,0,0,0,0,0,0,1,0,0,0,0,1,0⟩,
      ⟨-2592,0,0,0,1,0,0,0,0,0,0,0,0,1⟩] := by decide +kernel
    rw [r] at q
    norm_num [powerValue,hd,ht,hc,hx,hw,hb] at q
    linear_combination (-13)*q+(-8696+1812*z 9+1087*z 4*z 9-1087*z 10)*h31
  · have q := x_front z h 3
    have r : xFront 3=[
      ⟨-123120,3,0,2,0,0,0,0,0,0,1,0,0,0⟩,
      ⟨-97200,3,0,1,1,0,0,0,0,0,1,0,0,0⟩,
      ⟨-32400,3,0,0,2,0,0,0,0,0,1,0,0,0⟩,
      ⟨12960,2,0,1,0,1,0,0,0,0,1,0,0,0⟩,
      ⟨6480,2,0,0,1,1,0,0,0,0,1,0,0,0⟩,
      ⟨-324,1,0,0,0,2,0,0,0,0,1,0,0,0⟩,
      ⟨6480,3,0,0,0,0,0,1,0,0,1,0,0,0⟩,
      ⟨1555200,1,0,3,0,0,0,0,0,0,0,1,0,0⟩,
      ⟨1244160,1,0,2,1,0,0,0,0,0,0,1,0,0⟩,
      ⟨518400,1,0,1,2,0,0,0,0,0,0,1,0,0⟩,
      ⟨103680,1,0,0,3,0,0,0,0,0,0,1,0,0⟩,
      ⟨-88128,0,0,2,0,1,0,0,0,0,0,1,0,0⟩,
      ⟨-64800,0,0,1,1,1,0,0,0,0,0,1,0,0⟩,
      ⟨-21600,0,0,0,2,1,0,0,0,0,0,1,0,0⟩,
      ⟨-311040,1,0,1,0,0,0,1,0,0,0,1,0,0⟩,
      ⟨-155520,1,0,0,1,0,0,1,0,0,0,1,0,0⟩,
      ⟨7776,0,0,0,0,1,0,1,0,0,0,1,0,0⟩,
      ⟨12960,0,0,0,1,0,0,0,1,0,0,1,0,0⟩,
      ⟨-88128,1,0,2,0,0,0,0,0,0,0,0,1,0⟩,
      ⟨-64800,1,0,1,1,0,0,0,0,0,0,0,1,0⟩,
      ⟨-21600,1,0,0,2,0,0,0,0,0,0,0,1,0⟩,
      ⟨5184,0,0,1,0,1,0,0,0,0,0,0,1,0⟩,
      ⟨3456,0,0,0,1,1,0,0,0,0,0,0,1,0⟩,
      ⟨7776,1,0,0,0,0,0,1,0,0,0,0,1,0⟩,
      ⟨12960,1,0,0,1,0,0,0,0,0,0,0,0,1⟩] := by decide +kernel
    rw [r] at q
    norm_num [powerValue,hd,ht,hc,hx,hw,hb] at q
    linear_combination (-13)*q+(43479-9058*z 2-65218*z 4+3261*z 2*z 4+5435*z 5-9058*z 9+1450*z 2*z 9+3261*z 4*z 9+5435*z 10)*h31
  · have q := x_front z h 4
    have r : xFront 4=[
      ⟨64800,3,0,3,0,0,0,0,0,0,1,0,0,0⟩,
      ⟨-6480,2,0,2,0,1,0,0,0,0,1,0,0,0⟩,
      ⟨12,0,0,0,0,3,0,0,0,0,1,0,0,0⟩,
      ⟨-12960,3,0,1,0,0,1,0,0,0,1,0,0,0⟩,
      ⟨-622080,1,0,4,0,0,0,0,0,0,0,1,0,0⟩,
      ⟨-207360,1,0,3,1,0,0,0,0,0,0,1,0,0⟩,
      ⟨34560,0,0,3,0,1,0,0,0,0,0,1,0,0⟩,
      ⟨311040,1,0,2,0,0,1,0,0,0,0,1,0,0⟩,
      ⟨-103680,1,0,0,1,0,0,0,0,1,0,1,0,0⟩,
      ⟨34560,1,0,3,0,0,0,0,0,0,0,0,1,0⟩,
      ⟨-1728,0,0,2,0,1,0,0,0,0,0,0,1,0⟩,
      ⟨-1728,0,0,0,0,1,1,0,0,0,0,0,1,0⟩,
      ⟨5184,0,0,0,0,0,0,0,1,0,0,0,0,1⟩] := by decide +kernel
    rw [r] at q
    norm_num [powerValue,hd,ht,hc,hx,hw,hb] at q
    have v : (5184:K)*z 5*z 10=0 := mul_eq_zero.mpr (q.imp_left mul_eq_zero.mpr)
    linear_combination 9*v-1505*z 5*z 10*h31

#print axioms x_equations
end

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31


/- The calculation of ReflectionTenthCorner31.second_corner, with the
nonsquare test specialized to the one affine combination which occurs.
This distinction matters after extension of the auxiliary place. -/
namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
open MultiplicationBudget.BReflection MF25.ReflectionSixthPacket.RatJet
open MultiplicationBudget.BReflection.Balanced (Term Codes evalTerms termEval decode key_prod)
noncomputable section
set_option maxHeartbeats 30000000
set_option maxRecDepth 65000

open IsLocalRing
open MultiplicationBudget.BReflection.Balanced (ground ground_lift ground_small)


section
variable {K : Type} [Field K] [CharP K 31]

theorem x_pin (f g r : K) (hfg : f*g = -1)
    (hs : 12*f - 8 = 0) (hr : 12*g - r - 8 = 0) :
    f = 11 ∧ g = 14 ∧ r = 5 := by
  have h31 : (31 : K) = 0 := by simpa using CharP.cast_eq_zero K 31
  have hf : f = 11 := by linear_combination 13 * hs - (5*f - 3) * h31
  rw [hf] at hfg
  have hg : g = 14 := by linear_combination 17 * hfg - (6*g + 1) * h31
  rw [hg] at hr
  exact ⟨hf, hg, by linear_combination -hr + 5 * h31⟩

theorem x_pair (f g u s r : K) (hns : (2*f+8)^2≠6)
    (hfg : f*g = -1) (hs : f*u + 12*f - s - 8 = 0) (hr : u*g + 12*g - r - 8 = 0)
    (he : 3*f*u + 22*f*g + 2*f + 3*u*g + 2*u + 5*s + 2*g + 5*r + 9 = 0)
    (hz : s*r = 0) :
    u = 0 ∧ ((f = 11 ∧ g = 14 ∧ s = 0 ∧ r = 5) ∨
      (f = 14 ∧ g = 11 ∧ s = 5 ∧ r = 0)) := by
  have h31 : (31 : K) = 0 := by simpa using CharP.cast_eq_zero K 31
  have h : u * ((2*f + 8)^2 - 6) = 0 := by
    have hlin : 8*f*u + 8*u*g + 2*u = 0 := by
      linear_combination he - 22 * hfg + 5 * hs + 5 * hr - (2*f + 2*g - 3) * h31
    have hquad : u * (8*f^2 + 2*f - 8) = 0 := by
      linear_combination f * hlin - 8*u * hfg
    linear_combination 16 * hquad + u * (-4*f^2 + 6) * h31
  have hu := (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hns)
  simp only [hu, mul_zero, zero_mul, zero_add] at hs hr
  refine ⟨hu, ?_⟩
  rcases mul_eq_zero.mp hz with hsz | hrz
  · rw [hsz, sub_zero] at hs
    obtain ⟨hf, hg, hr5⟩ := x_pin f g r hfg hs hr
    exact Or.inl ⟨hf, hg, hsz, hr5⟩
  · rw [hrz, sub_zero] at hr
    obtain ⟨hg, hf, hs5⟩ := x_pin g f s (by rw [mul_comm, hfg]) hr hs
    exact Or.inr ⟨hf, hg, hs5, hrz⟩

#print axioms x_pin
#print axioms x_pair
end

open MultiplicationBudget.BReflection.Balanced (hasPole)
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {V : Valuation K Γ} {A L : K} {z : Fin 11→K}
    [CharP (ResidueField V.valuationSubring) 31]

theorem Chart.pair_0300b (p : Chart V A L z 0 (some 1) 1)
    (hu : hasPole V (z 4)=false) (hc : hasPole V (z 6)=false)
    (hd : picture V z 0=0) (ht : picture V z 3=0) (hz : picture V z 6=0) :
    let x := picture V z
    x 4=0 ∧ ((x 2=11 ∧ x 9=14 ∧ x 5=0 ∧ x 10=5) ∨
      (x 2=14 ∧ x 9=11 ∧ x 5=5 ∧ x 10=0)) := by
  have m := p.marked
  unfold signature at m
  rw [hu,hc] at m
  obtain ⟨a,b,c,d,e⟩ := x_equations _ m hd ht hz
  refine x_pair _ _ _ _ _ ?_ a b c d e
  let q : V.valuationSubring := ⟨z 2,p.bound _ (by decide) (by decide)⟩
  have f : (q:K)=z 2/(A*z 1) := by
    rw [show A=1 from p.md.one,show z 1=1 from p.tp.2.one,one_mul,div_one]
  have r := p.tests.six q f 2 8
  rw [picture_at z 2 (by decide) (by decide)]
  change (2*ground V (q:K)+8)^2≠6
  rw [ground_lift V q]
  simpa only [Int.cast_ofNat] using r

#print axioms Chart.pair_0300b

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
