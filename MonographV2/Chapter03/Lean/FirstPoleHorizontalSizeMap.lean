import FirstPoleHorizontalHighMap

/-! Read the two lower correction terms from the original coefficient cuts. Their bounds hold without a residue restriction on the sixth entry. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 6300000
set_option maxRecDepth 20000


namespace Quartic
variable {K : Type} [Field K]

namespace Horizontal

open Linear

namespace FiberRows
variable {A : ValuationSubring K} {a : FiberRows K}

variable (c : a.Inputs A)
include c

theorem Inputs.two_cuts {V : K[X]} (e : (parityGrade A.valuation (A.valuation a.ω)).Good V) :
    A.valuation (cut a.V 6 V)≤1 ∧ A.valuation (cut a.V 5 V/a.ω)≤1 := by
  have u := rescale_le c.win.ne (bounded_cut _ _ a.V V 6 c.win.good.v0 e)
  have v := rescale_le c.win.ne (bounded_cut _ _ a.V V 5 c.win.good.v0 e)
  rw [show (6:ℕ)%2=0 by decide,pow_zero,div_one] at u
  rw [show (5:ℕ)%2=1 by decide,pow_one] at v
  exact ⟨u,v⟩

theorem Inputs.low_pair : A.valuation a.K₀≤1 ∧ A.valuation a.L₀≤1 ∧
    (a.vf A=0 → reads A a.K₀ (a.vI A)) := by
  have grade : (parityGrade A.valuation (A.valuation a.ω)).Good a.R :=
    (c.win.lower_profile c.sys.ex c.p).grade
  obtain ⟨u,v⟩ := c.two_cuts grade
  obtain ⟨i,j⟩ := c.two_cuts c.win.good.p
  have q := reads.of_lt c.q
  have w := reads.of_lt c.win.small
  have t := reads.even (i:=6) c.win.good.v0 (by decide)
  have p := reads.even (i:=4) c.win.good.v0 (by decide)
  have b := c.read_three.sub (t.mul c.read_b)
  have h := c.read_g.mul ((c.read_x.mul (p.sub (square_read t))).add (w.mul c.small_b))
  have e := q.mul (reads.of_le i)
  have k := ((neg_read (reads.of_le u)).sub h).add e
  have m := ((neg_read (reads.of_le v)).sub
    (c.read_g.mul ((c.read_x.mul b).add p))).add (q.mul (reads.of_le j))
  refine ⟨k.1,?_,?_⟩
  · convert m.1 using 2
    unfold L₀ lowFive a5 FiberRows.b
    ring
  intro f
  have s : reads A (cut a.V 6 a.R) (-a.vI A) := by
    have p₀ := (c.win.leading_columns c.sys.ex c.p c.k c.h c.j f).1
    exact p₀
  exact carry (((neg_read s).sub h).add e) rfl (by rw [f];ring)

theorem Inputs.bounded_B : A.valuation a.B≤1 := by
  have a₀ := Horizontal.seventh_value c.win c.degree c.sys.ex c.p c.k c.b c.l c.d c.h
  obtain ⟨d,e,f⟩ := Horizontal.high_values c.win c.sys.ex c.p c.k c.b c.d
  have j := reads.even (i:=6) c.win.good.v0 (by decide)
  have v := reads.even (i:=4) c.win.good.v0 (by decide)
  have r := ((a₀.sub (c.read_b.mul e)).sub (j.mul f)).sub ((v.sub (j.mul j)).mul d)
  convert r.1 using 2
  unfold B rem7 FiberRows.b
  ring

theorem Inputs.entry_corrections [CharZero K] [CharZero (ResidueField A)] :
    A.valuation a.point.k₀≤1 ∧ A.valuation a.point.l₀≤1 ∧ A.valuation a.point.m₀≤1 ∧
    (a.vf A=0 → reads A a.point.k₀ (2*a.vI A) ∧ reads A a.point.m₀ (2*a.vI A/3)) := by
  have r := c.sys.scales.2.2.2.1
  obtain ⟨u,v,g⟩ := c.low_pair
  have p := (reads.of_le v).mul c.read_f
  have m := ((reads.of_le u).add p).add (reads.of_le c.bounded_B)
  refine ⟨(r.mul (reads.of_le u)).1,(r.mul (reads.of_le v)).1,(r.mul m).1,?_⟩
  intro z
  have j := c.n
  rw [z,mul_zero,zero_div] at j
  have s : reads A a.B (-2*a.vI A/3) :=
    Horizontal.remainder_value c.win c.degree c.sys.ex c.p c.k c.b c.l c.d c.h c.low j
  have h := r.mul (((g z).add p).add s)
  exact ⟨r.mul (g z),carry h rfl (by rw [z];ring)⟩

#print axioms Inputs.two_cuts
#print axioms Inputs.bounded_B
#print axioms Inputs.low_pair
#print axioms Inputs.entry_corrections
end FiberRows
end Horizontal
end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
