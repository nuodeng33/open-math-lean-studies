import KSFinalSnShared

namespace KSFinal
namespace SpinNorm

variable {K : Type*} [Field K]

def perp (x : Pair K) : Pair K := (x.2,-x.1)
def wedge (x y : Pair K) : K := pairDot x (perp y)

theorem wedge_reverse (x y : Pair K) : wedge y x = -wedge x y := by
  simp [wedge, pairDot, perp]
  ring

theorem pair_injective {x y u : Pair K} (h : wedge x y ≠ 0)
    (hu : pairDot x u = 0) (hv : pairDot y u = 0) : u = 0 := by
  have p : u.1 * wedge x y = pairDot x u * y.2 - pairDot y u * x.2 := by
    simp [wedge,pairDot,perp]; ring
  have q : u.2 * wedge x y = pairDot y u * x.1 - pairDot x u * y.1 := by
    simp [wedge,pairDot,perp]; ring
  rw [hu, hv, zero_mul, zero_mul, sub_zero] at p q
  exact Prod.ext ((mul_eq_zero.mp p).resolve_right h) ((mul_eq_zero.mp q).resolve_right h)

/-- A pair of adjacent rows cannot be proportional if equality of lines
propagates one step and opposite rows are independent. -/
theorem orbit_separates {x y z : Pair K} (hy : y ≠ 0) (opp : wedge x z ≠ 0)
    (step : wedge x y = 0 → wedge y z = 0) :
    wedge x y ≠ 0 := by
  intro h
  apply hy
  have h' := step h
  have q : perp y = 0 := pair_injective opp h (by
    change wedge z y = 0; rw [wedge_reverse,h',neg_zero])
  exact Prod.ext (neg_eq_zero.mp (congrArg Prod.snd q)) (congrArg Prod.fst q)

def readRow (a b : K) (x : Double K) (u : Pair K) : Pair K :=
  (a * pairDot x.1 u) • x.2 + (b * pairDot x.2 u) • x.1

theorem read_value (a b : K) (x : Double K) (u v : Pair K) :
    measure a b x u v = pairDot v (readRow a b x u) := by
  simp [measure,readRow,pairDot]
  ring

theorem read_nonzero {a b : K} (ha : a ≠ 0) (hb : b ≠ 0)
    {x : Double K} {u : Pair K} (hx : wedge x.1 x.2 ≠ 0) (hu : u ≠ 0) :
    readRow a b x u ≠ 0 := by
  intro hz
  have atAll (v : Pair K) : measure a b x u v = 0 := by
    rw [read_value,hz]; simp [pairDot]
  apply hu
  apply pair_injective hx
  · have e := atAll (perp x.1)
    have h0 : pairDot x.1 (perp x.1) = 0 := by simp [pairDot,perp]; ring
    have h1 : pairDot x.2 (perp x.1) ≠ 0 := by
      change wedge x.2 x.1 ≠ 0; rw [wedge_reverse]; exact neg_ne_zero.mpr hx
    rw [measure,h0,mul_zero,zero_mul,add_zero] at e
    exact (mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_right h1)).resolve_left ha
  · have e := atAll (perp x.2)
    have h0 : pairDot x.2 (perp x.2) = 0 := by simp [pairDot,perp]; ring
    rw [measure,h0,mul_zero,zero_add] at e
    exact (mul_eq_zero.mp e).resolve_left (mul_ne_zero hb hx)

theorem two_probes {a b : K} (ha : a ≠ 0) (hb : b ≠ 0)
    {x y z u v w : Pair K} (hy : y ≠ 0) (opp : wedge x z ≠ 0)
    (step : wedge x y = 0 → wedge y z = 0) (hu : u ≠ 0) (hw : wedge v w ≠ 0) :
    measure a b (x,y) u v ≠ 0 ∨ measure a b (x,y) u w ≠ 0 := by
  have h := orbit_separates hy opp step
  have g := read_nonzero ha hb (x := (x,y)) h hu
  rw [read_value,read_value]
  by_contra! p
  exact g (pair_injective hw p.1 p.2)

end SpinNorm
end KSFinal
