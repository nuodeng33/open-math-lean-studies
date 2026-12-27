import FirstPoleShadowLaws
import FirstPoleHiddenTop

/-! Reduction before taking the two shadows. Both errors arise from
a common infinitesimal scalar, the inverse of the displacement. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 20000


variable {K : Type} [Field K] {A : ValuationSubring K} {ω : K}
namespace Tangent

theorem quiet_relation (hn : ω≠0) (hs : A.valuation ω<1)
    {a : K} (ha : A.valuation a<1)
    {R T V W L H B : K[X]} (hb : Centered B 8) (ht : T=L+V*W)
    (e : V-B=C a*H)
    (low : lowSpace ((R+T*H)%ₘB))
    (r : (parityGrade A.valuation (A.valuation ω)).Good R)
    (t : (parityGrade A.valuation (A.valuation ω)).Good T)
    (v : (parityGrade A.valuation (A.valuation ω)).Good V)
    (w : (parityGrade A.valuation (A.valuation ω)).Good W)
    (l : (parityGrade A.valuation (A.valuation ω)).Good L)
    (h : (parityGrade A.valuation (A.valuation ω)).Good H) :
    let f := shadow A ω
    ∃ s t' q n : (ResidueField A)[X], s.natDegree≤2 ∧ t'.natDegree≤0 ∧
      f R 0+f L 0*f H 0=s+f V 0*q ∧
      f R 1+f L 1*f H 0+f L 0*f H 1=t'+f V 1*q+f V 0*n := by
  intro f
  let g := parityGrade A.valuation (A.valuation ω)
  let M := R+T*H
  let S := M%ₘB
  let Q := M/ₘB
  let U := Q-W*H
  have a0 : g.pure 0 a := ⟨ha.le,fun j => False.elim (by omega)⟩
  have b : g.Good B := by
    have y := g.good_sub v (g.good_mul (g.constant a0) h)
    rwa [←e,sub_sub_cancel] at y
  obtain ⟨q,s⟩ := g.good_div_mod M B (g.good_add r (g.good_mul t h)) b hb.monic (by rw [hb.degree])
  have u : g.Good U := g.good_sub q (g.good_mul w h)
  have er : g.Good (C a*(H*Q)) := g.good_mul (g.constant a0) (g.good_mul h q)
  have eq : R+L*H+C a*(H*Q)=S+V*U := by
    have j : R+T*H=S+B*Q := (modByMonic_add_div M B).symm
    unfold U
    linear_combination j-H*ht-Q*e
  have raw (i : ℕ) : f R i+f (L*H) i=f S i+f (V*U) i := by
    have y := congrArg (fun F => shadow A ω F i) eq
    change shadow A ω (R+L*H+C a*(H*Q)) i=shadow A ω (S+V*U) i at y
    rw [shadow_add hn (g.good_add r (g.good_mul l h)) er,shadow_add hn r (g.good_mul l h),
      shadow_times_small hn ha (g.good_mul h q),add_zero,shadow_add hn s (g.good_mul v u)] at y
    exact y
  have ds := shadow_low (A:=A) (τ:=ω) low
  refine ⟨f S 0,f S 1,f U 0,f U 1,ds.1,ds.2,?_,?_⟩
  · have y := raw 0
    unfold f at y
    rw [shadow_even_mul hn hs l h,shadow_even_mul hn hs v u] at y
    exact y
  have y := raw 1
  unfold f at y
  rw [shadow_odd_mul hn hs l h,shadow_odd_mul hn hs v u,←add_assoc,←add_assoc] at y
  exact y

#print axioms quiet_relation
end Tangent
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
