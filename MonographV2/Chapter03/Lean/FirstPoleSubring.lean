import FirstPoleLaw
import BRowNatural

/-! Integrality of the neutral section and of the coefficients which
enter the monic cubic-slot equation. No restriction on D₄ or on the tail. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Cubic
open Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 1250000
set_option maxRecDepth 24000

variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)

theorem integral_remainders {Y T : Six K} {F G : K} (e : Six.equations Y T F G)
    (hy : Six.bounded v Y) (hd : Six.bounded v T) (h₂ : v 2≤1) (h₃ : v 3≤1) :
    v F≤1 ∧ v G≤1 := by
  obtain ⟨a,b,d,z,f,g⟩ := hd
  obtain ⟨y,w,m,_,q,p⟩ := hy
  obtain ⟨_,hF,hG⟩ := e
  rw [hF,hG]
  constructor <;>
    (repeat' first | assumption | refine v.map_add_le ?_ ?_ | refine v.map_sub_le ?_ ?_ |
      refine Six.times_bounded v ?_ ?_)

section
variable [CharZero K] [Algebra PencilField K]
    {v : Valuation K Γ}

theorem source_integral (hc : CenteredAtZero v) (x : AffineB.Fiber (target K dst₁))
    (ht : Six.bounded v (highCoeffs x.val)) :
    let w := origInput x.val
    v w.a≤1 ∧ v w.b≤1 ∧ v w.d≤1 ∧ v w.f≤1 ∧ v w.g≤1 := by
  have t : v 2=1 := by simpa using hc.integer_unit 2 (by decide)
  have s : v 3=1 := by simpa using hc.integer_unit 3 (by decide)
  have h := integral_remainders v (Six.physical _) (high_target hc x) ht t.le s.le
  exact ⟨ht.1,ht.2.1,ht.2.2.1,h⟩

theorem neutral_bounds (hc : CenteredAtZero v) (x : AffineB.Fiber (target K dst₁))
    (ht : Six.bounded v (highCoeffs x.val)) :
    let Y := AffineB.F x.val
    let w := origInput x.val
    let Z := sectionT Y {w with x:=0}
    v (Z.coeff 3)≤1 ∧ v (hOf Y Z)≤1 ∧ v ((pOf Y Z).coeff 7)≤1 ∧
      v ((lOf Y Z).coeff 3-(wOf Y Z).coeff 2*w.g-(wOf Y Z).coeff 1*w.f)≤1 := by
  obtain ⟨a,b,d,f,g⟩ := source_integral hc x ht
  let w := origInput x.val
  let u := (baseMap K).comp (C.comp (algebraMap ℚ (L 31)))
  have hu (r : ℚ) : u r ∈ v.integer := hc.bound _
  let := (u.codRestrict v.integer hu).toAlgebra
  let φ : v.integer →ₐ[ℚ] K := rat v.integer.subtype
  let label : Fin 31 → v.integer := fun j =>
    ⟨target K dst₁ j,by rw [target_eq]; exact hc.bound _⟩
  let P := NormalB.target label
  let Y := AffineB.F x.val
  have hp : Centered P 32 := NormalB.target_top label
  have hpY : P.map φ.toRingHom=Y := by
    unfold P
    rw [NormalB.target_map]
    exact x.property.symm
  let input : RowInput v.integer := ⟨⟨w.a,a⟩,⟨w.b,b⟩,⟨w.d,d⟩,⟨w.f,f⟩,⟨w.g,g⟩,0,0,0,0,0,0⟩
  let S := sectionT P input
  let Z := sectionT Y {w with x:=0}
  have hs : Centered S 12 := section_center P input
  have hZ : S.map φ.toRingHom=Z := by
    unfold S
    rw [sectionT_map φ hp,hpY]
    have hi : mapInput φ input = (⟨w.a,w.b,w.d,w.f,w.g,0,0,0,0,0,0⟩:RowInput K) := by
      unfold mapInput input
      simp only [map_zero]
      rfl
    rw [hi]
    rfl
  have cap (a : v.integer) : v (φ a)≤1 := a.property
  have coeff {B : v.integer[X]} {Q : K[X]} (e : B.map φ.toRingHom=Q) (j : ℕ) :
      v (Q.coeff j)≤1 := by
    rw [←e,coeff_map]
    exact cap _
  have hh := h_map φ hp hs
  have hP := p_map φ (Y:=P) hs
  have hW := w_map φ hp hs
  have hL := l_map φ hp hs
  rw [hpY,hZ] at hh hP hW hL
  refine ⟨coeff hZ 3,?_,coeff hP 7,?_⟩
  · exact hh ▸ cap _
  · exact v.map_sub_le (v.map_sub_le (coeff hL 3) (Six.times_bounded v (coeff hW 2) g))
      (Six.times_bounded v (coeff hW 1) f)

end
#print axioms integral_remainders
#print axioms source_integral
#print axioms neutral_bounds
end
end MultiplicationBudget.BReflection.GeometricMass.Cubic
