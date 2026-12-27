import FirstPoleProjectMap

/-! A subfield of normalized coefficients is stable under monic
division in degree divisible by four. Apply this before expanding
the remainder to keep the freely varying displacements explicit. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 20000

variable {K : Type} [Field K] {A : ValuationSubring K}
    [CharZero (ResidueField A)] {τ : K} {D : IntermediateField ℚ (ResidueField A)}

def traceGrade (A : ValuationSubring K) [CharZero (ResidueField A)]
    {τ : K} (hn : τ≠0) (hs : A.valuation τ<1)
    (D : IntermediateField ℚ (ResidueField A)) : Grade K where
  pure := known A τ D
  zero := known.zero A τ D
  one := known.one A τ D
  add x y := known.add hn x y
  neg x := known.neg hn x
  mul x y := known.mul hn hs x y
  period {i j x} e h := known.cast (by omega) h

theorem trace_iff (hn : τ≠0) (hs : A.valuation τ<1) (F : K[X]) :
    (traceGrade A hn hs D).Good F ↔ tracked A τ D F := by
  constructor
  · intro f
    exact ⟨fun j => (f j).1,fun j => (f j).2⟩
  intro f
  exact fun j => f.known_at j

theorem tracked.division (hn : τ≠0) (hs : A.valuation τ<1)
    {F B : K[X]} (f : tracked A τ D F) (b : tracked A τ D B)
    (hm : B.Monic) (he : B.natDegree%4=0) :
    tracked A τ D (F/ₘB) ∧ tracked A τ D (F%ₘB) := by
  let g := traceGrade A hn hs D
  have c := g.good_div_mod F B ((trace_iff hn hs F).mpr f) ((trace_iff hn hs B).mpr b) hm he
  exact ⟨(trace_iff hn hs _).mp c.1,(trace_iff hn hs _).mp c.2⟩

theorem tracked.remainder (hn : τ≠0) (hs : A.valuation τ<1)
    {Y T V P B : K[X]} (ht : Centered T 12) (hb : Centered B 12)
    (hy : Y%ₘT+T*P+T*T*V=Y)
    (t : tracked A τ D T) (v : tracked A τ D V) (p : tracked A τ D P)
    (b : tracked A τ D B) (r : tracked A τ D (Y%ₘB)) :
    tracked A τ D Y := by
  let R := Y%ₘT
  let F := T*P+T*T*V
  have fy : R+F=Y := (add_assoc _ _ _).symm.trans hy
  have hF : tracked A τ D F := (t.mul hn hs p).add hn ((t.mul hn hs t).mul hn hs v)
  have z : R%ₘB=R := by
    apply (modByMonic_eq_self_iff hb.monic).mpr
    exact degree_lt_of_bound (show R.natDegree≤11 from Nat.le_of_lt_succ
      (rem_bound ht.monic ht.degree (by decide))) hb.monic hb.degree (by decide)
  have eq : Y%ₘB-F%ₘB=R := by
    have u := congrArg (fun Q : K[X] => Q%ₘB) fy
    change (R+F)%ₘB=Y%ₘB at u
    rw [←u,add_modByMonic,z,add_sub_cancel_right]
  have hr := r.sub hn (hF.division hn hs b hb.monic (by rw [hb.degree])).2
  rw [eq] at hr
  exact fy ▸ hr.add hn hF

theorem cut_five {V Z : K[X]} (hn : τ≠0) (hs : A.valuation τ<1)
    (v : tracked A τ D V)
    (z : (parityGrade A.valuation (A.valuation τ)).Good Z)
    (cut0 : ∀ j, 4 < j ∨ j=3 → cut V j Z=0)
    (h : ∀ j, j=0 ∨ j=1 ∨ j=2 ∨ j=4 ∨ j=8 → view A τ Z j∈D) :
    tracked A τ D Z := by
  refine ⟨z,?_⟩
  intro i
  by_cases he : i=0 ∨ i=1 ∨ i=2 ∨ i=4 ∨ i=8
  · exact h _ he
  have eight : known A τ D 8 (Z.coeff 8) := ⟨z 8,h 8 (by decide)⟩
  have c : Z.coeff i=Z.coeff 8*V.coeff i := sub_eq_zero.mp (cut0 i (by omega))
  rw [c]
  exact (known.cast (j:=i) (by omega) (eight.mul hn hs (v.known_at i))).2

theorem tracked.dfactor (hn : τ≠0) (hs : A.valuation τ<1)
    {T W : K[X]} {t c s r : K} (a : tracked A τ D T) (b : tracked A τ D W)
    (t0 : known A τ D 0 t) (c0 : known A τ D 0 c)
    (s0 : known A τ D 2 s) (r0 : known A τ D 1 r) :
    tracked A τ D (dFactor T W t c s r) := by
  have rX : tracked A τ D (C r*X) := by simpa only [pow_one] using r0.mono
  exact (((a.add hn (t0.C.mul hn hs b)).add hn s0.mono).add hn rX).add hn c0.C

#print axioms tracked.division
#print axioms tracked.remainder
#print axioms cut_five
#print axioms tracked.dfactor
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
