import FirstPeakSlopes
import FirstPeakHead

/-! The constant-pole slope system, without the two lower displacements. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000

open IsLocalRing MF25.ReflectionSixthPacket Source
variable {K : Type} [Field K] [CharZero K]

def PoleRows (w : RowInput K) : Prop :=
  let d := trial (X^32) w 0
  let P := pOf d.Y d.T
  w.s=0 ∧ w.r=0 ∧ d.N=0 ∧ d.L.coeff 6=w.f ∧ d.L.coeff 5=w.g ∧
   ∀ i : ℕ, i=6 ∨ i=5 ∨ i=3 →
    P.coeff i+2*w.t*d.L.coeff i-P.coeff 8*d.V.coeff i=0

theorem remove_displacements (w : RowInput K)
    (e : ∀ i : ℕ, i=10 ∨ i=9 ∨ i=7 ∨ i=6 ∨ i=5 ∨ i=3 →
      coefficient (trial (X^32) w 0) i=0) : PoleRows w := by
  let d := trial ((X:K[X])^32) w 0
  let P := pOf d.Y d.T
  have hy : Centered d.Y 32 := by
    have t := NormalB.target_top (fun _ : Fin 31 => (0:K))
    change Centered ((X:K[X])^32) 32
    simpa [NormalB.target,NormalB.series] using t
  have ht : Centered d.T 12 := prefix_top _ _ _
  have hv : Centered d.V 8 := v_top hy ht
  obtain ⟨h7,h6,h5,_,h10,h9⟩ := free_rows (Y:=d.Y) hy w 0
  have l7 : d.L.coeff 7=0 := h7
  have l : d.L.natDegree≤6 := degree_drop_of_coeff
    (Nat.le_of_lt_succ (show d.L.natDegree<8 from l_bound hy ht)) l7 (by decide)
  have p10 : P.coeff 10=0 := h10
  have p9 : P.coeff 9=0 := h9.trans (mul_zero _)
  have eq (i : ℕ) (h : i=10 ∨ i=9 ∨ i=7 ∨ i=6 ∨ i=5 ∨ i=3) :
      2*(w.s*d.V.coeff (i-2)+w.r*d.V.coeff (i-1))-P.coeff i-2*w.t*d.L.coeff i-
        (2*w.s*d.V.coeff 6-P.coeff 8)*d.V.coeff i=0 := e i h
  have a := eq 10 (by decide)
  have b := eq 9 (by decide)
  have c := eq 7 (by decide)
  norm_num only [Nat.reduceSub,hv.top,hv.prev (by decide),p10,p9,l7,
    coeff_eq_zero_above hv.degree.le (by decide : 8<9),
    coeff_eq_zero_above hv.degree.le (by decide : 8<10),
    coeff_eq_zero_above l (by decide : 6<9),coeff_eq_zero_above l (by decide : 6<10)] at a b c
  have hs : w.s=0 := by linear_combination a/2
  have hr : w.r=0 := by linear_combination b/2
  refine ⟨hs,hr,?_,h6,h5,?_⟩
  · change d.V.coeff 4*0-P.coeff 7=0
    rw [hs,hr] at c
    linear_combination c
  intro i hi
  have q := eq i (by omega)
  rw [hs,hr] at q
  change P.coeff i+2*w.t*d.L.coeff i-P.coeff 8*d.V.coeff i=0
  linear_combination -q

theorem Model.pole_rows [Algebra PencilField K] {A : ValuationSubring K}
    [CharZero (ResidueField A)] {Y : K[X]} {w : RowInput K} (h : Model A.valuation Y w)
    (hc : CenteredAtZero A.valuation) (ht : A.valuation w.t≤1) (hs : A.valuation w.s≤1)
    (hr : A.valuation w.r≤1) (hz : 1<A.valuation w.c) :
    PoleRows (shadow A w w.t 0 w.s w.r) :=
  remove_displacements _ (fun i hi => h.slope_all hc ht hs hr hz i (by omega))

#print axioms remove_displacements
#print axioms Model.pole_rows
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
