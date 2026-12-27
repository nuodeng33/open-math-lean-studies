import FirstPoleFreeEntry
import FirstPoleFreeOdd
import FirstPoleHorizontalTermsMap
import FirstPoleFreeBounds
import FirstPoleFreeTail
import FirstPoleFreeColumn

/-! Exclude the nonzero linear displacement direction at the retained places of the first pencil. All seven equations return to the original two monic divisions. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 8600000
set_option maxRecDepth 20000


namespace Quartic
variable {K : Type} [Field K]

namespace Linear

section
variable [CharZero K] [Algebra PencilField K] {A : ValuationSubring K}

def linearDirection (A : ValuationSubring K) (x : AffineB.Fiber (target K dst₁)) (ω : K) : Prop :=
    let a := origInput x.val
    let Y := AffineB.F x.val
    let T := sectionT Y a
    let V := vOf Y T
    let W := wOf Y T
    let L := lOf Y T
    let P := pOf Y T
    let v := view A ω V
    let w := view A ω W
    let l := view A ω L
    let p := view A ω P
    let z := a.t⁻¹
    let y := red A (z*a.r/ω)
    let b := interceptL w l
    (ω=W.coeff 1/3 ∧ v 5= -2 ∧ w 1=3 ∧ y= -8/3 ∧ 1<A.valuation a.x ∧ l 6=0 ∧
     A.valuation (z*a.c)≤1 ∧ A.valuation a.s≤1 ∧
     interceptD v w=0 ∧ b≠0 ∧ interceptU w p≠0 ∧
     p 7=2*b ∧ red A a.s= -3*b/8 ∧ red A (z*a.c)= -3*l 5/16)

def secondaryDirection (A : ValuationSubring K) (x : AffineB.Fiber (target K dst₁)) (ω : K) : Prop :=
    let a := origInput x.val
    let Y := AffineB.F x.val
    let T := sectionT Y a
    let V := vOf Y T
    let W := wOf Y T
    let L := lOf Y T
    let P := pOf Y T
    let v := view A ω V
    let w := view A ω W
    let l := view A ω L
    let p := view A ω P
    let z := a.t⁻¹
    let y := red A (z*a.r/ω)
    (ω=a.g ∧ w 1=0 ∧ v 5=0 ∧ l 5=1 ∧ y=0 ∧ p 7=2*l 6/3 ∧
     (l 6=0 → separated v w l p))


theorem linear_exclusion (hc : CenteredAtZero A.valuation)
    (x : AffineB.Fiber (target K dst₁)) {ω : K}
    (large : A.valuation (parameter K)<A.valuation ω)
    (rest : Remaining A x ω) (primary : linearDirection A x ω)
    (diff : A.valuation (ω^2)≠A.valuation (((origInput x.val).x⁻¹)^2)) : False := by
  let : CharZero (ResidueField A) := residual_charZero hc
  let a := origInput x.val
  let Y := AffineB.F x.val
  let T := sectionT Y a
  let V := vOf Y T
  let W := wOf Y T
  let L := lOf Y T
  let P := pOf Y T
  let O := Y%ₘT
  let Q := Y/ₘT
  let U := wbar V W
  let D := shiftR0 Q V
  let M := shiftR1 Q V U
  let N := shiftR2 Q V U
  let v := view A ω V
  let w := view A ω W
  let l := view A ω L
  let p := view A ω P
  let z := a.t⁻¹
  let b := interceptL w l
  obtain ⟨win,_,_,hk,ex,dh,_,_,dj,p₀,_⟩ := rest
  change Window A ω T V W L P O a.t a.c a.s a.r z at win
  obtain ⟨sc,db,dl,dy,ax,f,c₀,s₀,dd,bl,bu,p₇,se,ce⟩ := primary
  change ω=W.coeff 1/3 at sc
  change 1<A.valuation a.x at ax
  change b≠0 at bl
  change p 7=2*b at p₇
  change p 11=0 at p₀
  have lw : W.coeff 1=3*ω := by rw [sc,mul_div_cancel₀ _ (by norm_num : (3:K)≠0)]
  have nx : a.x≠0 := A.valuation.ne_zero_iff.mp (zero_lt_one.trans ax).ne'
  have ti : A.valuation a.x⁻¹<1 := by rw [map_inv₀];exact inv_lt_one_of_one_lt₀ ax
  have hy : Centered Y 32 := AffineB.F_top _
  have ht : Centered T 12 := section_center Y a
  have hp : P.natDegree≤11 := Nat.le_of_lt_succ (p_bound ht)
  have r₀ := original_equations x.val ω win nx lw
  have gy := target_grade A.valuation (A.valuation ω) hc x large.le
  obtain ⟨gD,gM,gN,_,_⟩ := graded_four (parityGrade A.valuation (A.valuation ω))
    hy ht gy win.good.t win.good.v0 win.good.w
  obtain ⟨ak,ah⟩ := win.linear_limits ex p₀ hk dh dj f c₀ s₀ dd dy se ce
  change reads A (a.t*kCol V W) (-b/8) at ak
  change reads A (a.t*(adjustedH V W/ω)) (-4*b/3) at ah
  have hu := val_unit ah (div_ne_zero (mul_ne_zero (by norm_num) bl) (by norm_num))
  obtain ⟨at₀,fast⟩ := fast_ratio hc x win p₀ ak.1 hu
  have yk : ∀ i : ℕ, i%2=1 → A.valuation (a.t*(Y.coeff i/ω))≤1 :=
    cutoff_target hc x at₀
  have cr := correction_bound win yk ak.1 ah.1
  have eq : Y.coeff 29=3*V.coeff 5+2*W.coeff 1 := (top_three hy ht).2.2.2.2.2
  obtain ⟨mn,nn,_⟩ := original_expansion x.val ω win
  change M=firstRest V W L P at mn
  change N=wbar V W*secondBase V W L-C (secondHead V W)*V at nn
  have bd := combination_bounded win gD
  have bn := second_combination_bounded win gN nn ak.1 ah.1 lw eq (yk 29 (by decide))
  have aq : reads A (lambdaCol V W/ω) (-8) := by
    have e := (reads.odd (i:=5) win.ne win.good.v0 (by decide)).sub
      (reads.odd (i:=1) win.ne win.good.w (by decide)).twice
    rw [db,dl] at e
    unfold lambdaCol
    convert e using 1 <;> ring
  have sh : reads A a.s (-3*b/8) := ⟨s₀,se⟩
  have ch : reads A (z*a.c) (-3*l 5/16) := ⟨c₀,ce⟩
  have yh : reads A (z*a.r/ω) (-8/3) := ⟨win.reduced_shift,dy⟩
  have mh : reads A (M.coeff 6) b ∧ reads A (mixedRow W M/ω) (-8*b) := by
    rw [mn]
    exact first_values win f p₀ hk dh dj db dl dd
  obtain ⟨rr,rm,rb,rc,ra⟩ := surviving (Y:=Y) (T:=T) (P:=P) (L:=L)
    (O:=O) (c:=a.c) (u:=a.u) (M:=M) (D:=D) (N:=N) (a:=b) (z:=z) (r:=a.r)
    win.ne ti gD gM gN bd bn aq ak ah sh yh mh.1 mh.2
  have low := original_pair hc x large win hk p₀ db f dd
  obtain ⟨rt,rs⟩ := error_values win hp ex p₀ hk db dl dy dh low p₇ ak sh ch
  have nh : reads A (adjustedN V P/ω) (-2*b) := by
    have a₀ := win.n_read
    change reads A _ (directionN v p) at a₀
    rw [directionN,p₀,mul_zero,zero_sub,p₇] at a₀
    simpa only [neg_mul] using a₀
  have fs : A.valuation (z/a.x⁻¹)<1 := by rw [div_inv_eq_mul];exact fast
  have lim : (originalData x.val ω).Limits A b (interceptU w p) (l 5) :=
    ⟨bl,bu,inv_ne_zero nx,win.inv_ne,ti,fs,fun le => lt_of_le_of_ne le diff,
      ah,nh,yh,rr,ak,rm,cr,rb,rc,ra,reads.odd (i:=5) win.ne win.good.l (by decide),rt,rs⟩
  exact Data.impossible r₀ lim

#print axioms linear_exclusion
end


section
open MF25.ReflectionSixthPacket.Chart
variable [CharZero K] [Algebra PencilField K] {A : ValuationSubring K}
variable {q : FirstPlaces} {σ : FirstEmb K}

theorem secondary_only (hc : CenteredAtZero A.valuation)
    (hq : retainedAway q) (hs : supports A.valuation q σ)
    (ht : Six.bounded A.valuation (highCoeffs (original K σ).val))
    (pole : 1<A.valuation (origInput (original K σ).val).t) :
    let x := original K σ
    let ω := (origInput x.val).g
    A.valuation ω=oddScale A.valuation x ∧ A.valuation (parameter K)<A.valuation ω ∧
      Remaining A x ω ∧ secondaryDirection A x ω := by
  intro x ω
  have sm := oddScale_lt hc hs hq ht
  obtain ⟨τ,e,r,k⟩ := normalize_remaining hc x ht pole sm
  have big := (precedes_target hc x ht pole).trans_eq e.symm
  have z : linearDirection A x τ ∨ secondaryDirection A x τ := leading_models hc x big r k
  rcases z with p|s
  · have diff : A.valuation (τ^2)≠A.valuation (((origInput x.val).x⁻¹)^2) := by
      obtain ⟨sc,_,_,_,ax,_⟩ := p
      have nx := A.valuation.ne_zero_iff.mp (zero_lt_one.trans ax).ne'
      rw [sc]
      exact odd_product hq hs nx
    exact False.elim (linear_exclusion hc x big r p diff)
  have sc : τ=ω := s.1
  rw [←sc]
  exact ⟨e,big,r,s⟩

#print axioms secondary_only
end

end Linear
end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
