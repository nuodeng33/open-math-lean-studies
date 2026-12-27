import FirstPoleBaseIntegral
import FirstPoleCenter
import BRowNaturalFull

/-! Recover the ordered source over the valuation ring. This uses the
actual two free displacements and the two original monic divisions. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 20000

variable {K Γ : Type} [Field K] [CharZero K] [Algebra PencilField K]
    [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ}

theorem regular_source (hc : CenteredAtZero v) (x : AffineB.Fiber (target K dst₁))
    (ht : Six.bounded v (highCoeffs x.val))
    (h4 : v ((AffineB.twelfth x.val).coeff 4)≤1)
    (hx : v (origInput x.val).x≤1) (hu : v (origInput x.val).u≤1)
    (hz : v (origInput x.val).c≤1) (hs : v (origInput x.val).s≤1)
    (hr : v (origInput x.val).r≤1) :
    ∀ j, v (x.val j)≤1 := by
  obtain ⟨a,b,d,f,g⟩ := Cubic.source_integral hc x ht
  let w := origInput x.val
  let u := (baseMap K).comp (C.comp (algebraMap ℚ (L 31)))
  have h (r : ℚ) : u r ∈ v.integer := hc.bound _
  let := (u.codRestrict v.integer h).toAlgebra
  let φ : v.integer →ₐ[ℚ] K := rat v.integer.subtype
  obtain ⟨Y,_,hy,_,he,_⟩ := Cubic.integral_model hc x ht
  let input : RowInput v.integer := ⟨⟨w.a,a⟩,⟨w.b,b⟩,⟨w.d,d⟩,⟨w.f,f⟩,⟨w.g,g⟩,
    ⟨w.x,hx⟩,⟨w.t,h4⟩,⟨w.u,hu⟩,⟨w.c,hz⟩,⟨w.s,hs⟩,⟨w.r,hr⟩⟩
  have hr' := recover_map φ hy input
  change φ ∘ recover Y input=recover (Y.map v.integer.subtype) (origInput x.val) at hr'
  rw [he,recover_extract] at hr'
  intro i
  rw [←hr']
  exact (recover Y input i).property

theorem residual_alternative (hc : CenteredAtZero v)
    (x : AffineB.Fiber (target K dst₁)) (ht : Six.bounded v (highCoeffs x.val))
    (h4 : v ((AffineB.twelfth x.val).coeff 4)≤1)
    (hs : v (origInput x.val).s≤1) (hr : v (origInput x.val).r≤1)
    (ex : escapes v x) :
    let w := origInput x.val
    1 < v w.c ∨ 1 < v w.x ∨ 1 < v w.u := by
  dsimp only
  by_contra! q
  exact ex (regular_source hc x ht h4 q.2.1 q.2.2 q.1 hs hr)

#print axioms regular_source
#print axioms residual_alternative
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
