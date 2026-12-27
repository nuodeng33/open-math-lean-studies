import FirstPeakConic

/-! Alternatives forbidden by the odd conic, including a pole of the second quotient. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000

open IsLocalRing MF25.ReflectionSixthPacket Source
variable {K : Type} [Field K]

theorem Line.slope_small {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {x u a b : K} (h : Line v x u a b) (hx : v x≤1)
    (hu : 1<v u) : v b<1 := by
  have q := h.estimate.trans (max_le le_rfl (pow_le_one₀ zero_le hx))
  have t : v (x^3)≤1 := by rw [map_pow];exact pow_le_one₀ zero_le hx
  have e := v.map_sub_le q (Six.times_bounded v t h.coefficient)
  rw [add_sub_cancel_left,map_mul] at e
  by_contra! f
  exact e.not_gt (hu.trans_le (le_mul_of_one_le_left zero_le f))

variable [CharZero K] [Algebra PencilField K] {A : ValuationSubring K}
    {Y : K[X]} {w : RowInput K}

def Tied (A : ValuationSubring K) (w : RowInput K) : Prop :=
  red A w.a=1 ∧ red A w.b≠0 ∧ circle (red A w.d) (red A w.x)≠0

theorem simplify_entrance {E : Type} [Field E] (d : Division E)
    (hf : d.F=0) (hg : d.G=0) : d.J=d.L.coeff 3 := by
  rw [Division.J,hf,hg,mul_zero,mul_zero,sub_zero,sub_zero]

set_option maxHeartbeats 360000 in
theorem Tied.block [CharZero (ResidueField A)] (t : Tied A w) (h : Model A.valuation Y w)
    (hc : CenteredAtZero A.valuation) (hx : A.valuation w.x≤1)
    (hf : red A w.f=0) (hg : red A w.g=0)
    (hj : let d := trial (X^32) (shadow A w 0 0 0 0) (red A (entry Y w))
          d.L.coeff 3=red A (entry Y w)) : False := by
  let z := shadow A w 0 0 0 0
  let p := red A (entry Y w)
  let x := red A w.x
  let d := trial (X^32) z p
  have eq : d.J=p := (simplify_entrance d hf hg).trans hj
  have k : circle z.d x=0 := on_circle z p x t.1 t.2.1 (h.live hc hx) hf hg eq
  exact t.2.2 k

theorem Tied.u (t : Tied A w) (h : Model A.valuation Y w) (hc : CenteredAtZero A.valuation)
    (hx : A.valuation w.x≤1) (hs : A.valuation w.s≤1) (hr : A.valuation w.r≤1) :
    A.valuation w.u≤1 := by
  let _ : CharZero (ResidueField A) := residual_charZero hc
  by_contra! u
  obtain ⟨e,f,g⟩ := h.lines hc hs hr
  have a := (red_vanish h.f).mpr (e.slope_small hx u)
  have b := (red_vanish h.g).mpr (f.slope_small hx u)
  have v := ((h.read_columns hc).2.2.1 3).sub (reads.of_le (h.p11 hc))
  exact t.block h hc hx a b (sub_eq_zero.mp (v.2.symm.trans
    ((red_vanish v.1).mpr (g.slope_small hx u))))

theorem Passage.tied {q : FirstPlaces} {σ : FirstEmb K} {ρ : K}
    (hc : CenteredAtZero A.valuation) (hs : supports A.valuation q σ)
    (hf : Odd (firstInertia q)) (h : Passage A.valuation (original K σ) ρ)
    (ha : (inputAt (original K σ) ρ).a=1)
    (hb : A.valuation (inputAt (original K σ) ρ).b=1) :
    let y := inputAt (original K σ) ρ
    A.valuation y.x≤1 ∧ Tied A y := by
  have m := h.model hc
  have t := m.tied_x hc ha hb
  refine ⟨t,?_,fun e => ((red_vanish m.b).mp e).ne hb,avoid_circle hs hf ha m.d t⟩
  rw [ha,red_one]

#print axioms Line.slope_small
#print axioms simplify_entrance
#print axioms Tied.block
#print axioms Tied.u
#print axioms Passage.tied
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
