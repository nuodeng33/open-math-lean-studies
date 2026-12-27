import FirstPoleWideFinal
import FirstPoleFreeRead

/-! Choose the two canonical scales on the actual fiber. Determine the seventh coordinate in both cases and the remaining triangular coordinates in the first case. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 6800000
set_option maxRecDepth 20000


namespace Quartic
variable {K : Type} [Field K]

section
variable [CharZero K] [Algebra PencilField K] {A : ValuationSubring K}

omit [CharZero K] [Algebra PencilField K] in
theorem scalar_at_unit {u ω : K} (hn : ω≠0) {a : ResidueField A}
    (r : reads A (u/ω) a) (na : a≠0) :
    A.valuation u=A.valuation ω := by
  have n := val_unit r na
  rw [map_div₀] at n
  simpa only [one_mul] using (div_eq_iff (A.valuation.ne_zero_iff.mpr hn)).mp n

def canonical (A : ValuationSubring K) (x : AffineB.Fiber (target K dst₁)) (ω : K) : Prop :=
    let a := origInput x.val
    let Y := AffineB.F x.val
    let T := sectionT Y a
    let W := wOf Y T
    let L := lOf Y T
    (ω=W.coeff 1/3 ∧ view A ω W 1=3) ∨
      (ω=a.g ∧ view A ω W 1=0 ∧ view A ω L 5=1)

theorem normalize_remaining (hc : CenteredAtZero A.valuation)
    (x : AffineB.Fiber (target K dst₁)) (ht : Six.bounded A.valuation (highCoeffs x.val))
    (pole : 1<A.valuation (origInput x.val).t) (small : oddScale A.valuation x<1) :
    ∃ ω : K, A.valuation ω=oddScale A.valuation x ∧ Remaining A x ω ∧ canonical A x ω := by
  obtain ⟨τ,hτ,sc,_⟩ := representative A.valuation x
  obtain ⟨win,_,_,_,_,_,_,_,_,_,cases⟩ := remaining_directions hc x ht pole small sc
  let a := origInput x.val
  let Y := AffineB.F x.val
  let T := sectionT Y a
  let W := wOf Y T
  let L := lOf Y T
  have r : reads A (W.coeff 1/τ) (view A τ W 1) := reads.odd (i:=1) hτ win.good.w (by decide)
  have g : reads A (L.coeff 5/τ) (view A τ L 5) := reads.odd (i:=5) hτ win.good.l (by decide)
  rcases cases with ⟨nz,_⟩|⟨ew,_,_,ng⟩
  · let ω := W.coeff 1/3
    have val : A.valuation ω=oddScale A.valuation x := by
      have three0 : A.valuation 3=1 := by simpa using hc.integer_unit 3 (by decide)
      unfold ω
      rw [map_div₀,three0,div_one,scalar_at_unit hτ r nz,sc]
    have wn := A.valuation.ne_zero_iff.mp (val.trans_ne (oddScale_pos A.valuation x).ne')
    refine ⟨ω,val,remaining_directions hc x ht pole small val,Or.inl ⟨rfl,?_⟩⟩
    change view A ω W 1=3
    have q : W.coeff 1/ω=3 := by
      apply (div_eq_iff wn).mpr
      unfold ω
      exact (mul_div_cancel₀ _ (by norm_num : (3:K)≠0)).symm
    rw [view,layer_odd _ _ (by decide),q]
    exact (three (A:=A)).2
  have ok : SectionOK Y a T := sectionT_ok (AffineB.F_top _) _
  have l5 : L.coeff 5=a.g := ok.L5
  have val : A.valuation a.g=oddScale A.valuation x := by
    rw [←l5,scalar_at_unit hτ g ng,sc]
  have gn := A.valuation.ne_zero_iff.mp (val.trans_ne (oddScale_pos A.valuation x).ne')
  refine ⟨a.g,val,remaining_directions hc x ht pole small val,Or.inr ⟨rfl,?_,?_⟩⟩
  · change view A a.g W 1=0
    have m := (red_vanish r.1).mp (r.2.trans ew)
    rw [map_div₀,sc] at m
    rw [view,layer_odd _ _ (by decide)]
    exact (reads.of_lt (A:=A) (x:=W.coeff 1/a.g) (by rwa [map_div₀,val])).2
  change view A a.g L 5=1
  rw [view,layer_odd _ _ (by decide),l5,div_self gn,red_one]

#print axioms scalar_at_unit
#print axioms normalize_remaining
end

section
variable [CharZero K] [Algebra PencilField K] {A : ValuationSubring K}

def leading (A : ValuationSubring K) (x : AffineB.Fiber (target K dst₁)) (ω : K) : Prop :=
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
     p 7=2*b ∧ red A a.s= -3*b/8 ∧ red A (z*a.c)= -3*l 5/16) ∨
    (ω=a.g ∧ w 1=0 ∧ v 5=0 ∧ l 5=1 ∧ y=0 ∧ p 7=2*l 6/3 ∧
     (l 6=0 → separated v w l p))

theorem leading_models (hc : CenteredAtZero A.valuation)
    (x : AffineB.Fiber (target K dst₁)) {ω : K}
    (large : A.valuation (parameter K)<A.valuation ω)
    (h : Remaining A x ω) (n : canonical A x ω) :
    leading A x ω := by
  let : CharZero (ResidueField A) := residual_charZero hc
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
  obtain ⟨win,_,_,k,_,_,ly,ew,j,p0,cases⟩ := h
  obtain ⟨p7,rk⟩ := original_split hc x large win k j p0
  change directionL v w=3*y at ly
  change 3*v 5+2*w 1=0 at ew
  change p 11=0 at p0
  change p 7= -v 5*b+l 6*(v 5*(w 0-w 2^2)+2*l 5/3) at p7
  rcases n with ⟨scale,q⟩|⟨scale,q,g⟩
  · change w 1=3 at q
    have ev : v 5= -2 := by linear_combination (ew-2*q)/3
    have ey : y= -8/3 := by
      unfold directionL at ly
      linear_combination (ev-2*q-ly)/3
    rcases cases with ⟨_,_,pole,f,cb,sb,fr,ns⟩|⟨s0,_⟩
    · change l 6=0 at f
      change l 5=2*red A (z*a.c)*y at fr
      change 2*red A a.s*y= -directionN v p at ns
      obtain ⟨d,bl,u⟩ := (rk f).2 (ev.trans_ne (by norm_num))
      have pp : p 7=2*b := by rw [ev,f] at p7;linear_combination p7
      refine Or.inl ⟨scale,ev,q,ey,pole,f,cb,sb,d,bl,u,pp,?_,?_⟩
      · rw [directionN,p0,mul_zero,zero_sub,neg_neg,ey,pp] at ns
        linear_combination -3*ns/16
      rw [ey] at fr
      linear_combination 3*fr/16
    have h0 : (3:ResidueField A)=0 := q.symm.trans s0
    norm_num at h0
  change w 1=0 at q
  change l 5=1 at g
  rcases cases with ⟨ne,_⟩|⟨_,ev,ey,_⟩
  · exact False.elim (ne q)
  refine Or.inr ⟨scale,q,ev,g,ey,?_,fun f => (rk f).1⟩
  change v 5=0 at ev
  rw [ev,g] at p7
  linear_combination p7

#print axioms leading_models
end

end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
