import FirstPoleTiedMidPole
import FirstPoleTiedBig
import FirstPoleTiedAmbient

/-! The finite and one-pole regimes on the unit odd directions. The first three exclusions use the actual five ideal certificates as one explicit hypothesis. -/
namespace MultiplicationBudget.BReflection.Balanced
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 9600000

open IsLocalRing
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {V : Valuation K Γ} {z : Fin 11 → K} {R S : K} [CharP (ResidueField V.valuationSubring) 31]

theorem mb_excluded (units : TiedBig.Units) (p : Chart V false false R S z)
    (a : V (z 0)<1) (b : z 1=1) (u : V (z 7)≤1) : False := by
  by_cases c : 1<V (z 8)
  · exact mb_pole p a b u c
  have e := p.initial
  have hu : hasPole V (z 7)=false := decide_eq_false (not_lt.mpr u)
  have hc : hasPole V (z 8)=false := decide_eq_false c
  rw [hu,hc] at e
  exact reject_mb00 units (picture V z) (picture_zero (by decide) (by decide) a)
    (picture_one (by decide) (by decide) b) e

theorem nab_pole (units : TiedBig.Units) (p : Chart V true false R S z)
    (a : z 0=1) (b : z 1=1) (u : V (z 7)≤1) : 1<V (z 8) := by
  by_contra c
  have e := p.initial
  have hu : hasPole V (z 7)=false := decide_eq_false (not_lt.mpr u)
  have hc : hasPole V (z 8)=false := decide_eq_false c
  rw [hu,hc] at e
  exact reject_nab00 units (picture V z) (picture_one (by decide) (by decide) a)
    (picture_one (by decide) (by decide) b) e

theorem pdb_pole (units : TiedBig.Units) (p : Chart V false true R S z)
    (d : z 2=1) (b : z 1=1) (u : V (z 7)≤1) : 1<V (z 8) := by
  by_contra c
  have e := p.initial
  have hu : hasPole V (z 7)=false := decide_eq_false (not_lt.mpr u)
  have hc : hasPole V (z 8)=false := decide_eq_false c
  rw [hu,hc] at e
  exact reject_pdb00 units (picture V z) (picture_one (by decide) (by decide) b)
    (picture_one (by decide) (by decide) d) e

theorem odd_unit_away (units : TiedBig.Units) (p : Chart V false false R S z)
    (a : z 0=1) (b : V (z 1)<1) (o : ∃ j,V (z (oddIdx j))=1) :
    V (z 4)=1 ∧ V (z 5)<1 ∧ V (z 7)≤1 ∧ 1<V (z 8) := by
  have y0 : picture V z 0=1 := picture_one (by decide) (by decide) a
  have y1 : picture V z 1=0 := picture_zero (by decide) (by decide) b
  have a1 : V (z 4)=1 ∨ V (z 10)=1 := by
    obtain ⟨i,hi⟩ := o
    fin_cases i
    · exact (b.ne hi).elim
    · exact .inl hi
    · exact .inr hi
  have e := p.initial
  have nr : V (z 10)≠1 := by
    intro h
    have k : picture V z 10≠0 := by
      rw [picture_at _ _ (by decide) (by decide)]
      exact ground_ne V h
    cases hu : hasPole V (z 7) <;> cases hc : hasPole V (z 8) <;> rw [hu,hc] at e
    · exact reject_au00r units _ y0 y1 k e
    · exact reject_au01r _ y0 y1 (pole_c hc) k e
    · exact reject_au10r _ y0 y1 (pole_u hu) k e
    · exact reject_au11r _ y0 y1 (pole_u hu) (pole_c hc) k e
  have g := a1.resolve_right nr
  have k : picture V z 4≠0 := by
    rw [picture_at _ _ (by decide) (by decide)]
    exact ground_ne V g
  cases hu : hasPole V (z 7) <;> cases hc : hasPole V (z 8) <;> rw [hu,hc] at e
  · exact (reject_au00g units _ y0 y1 k e).elim
  · refine ⟨g,small_coord p (by decide) (by decide) ?_,pole_false hu,pole_true hc⟩
    by_contra hx
    exact reject_au01x _ y0 y1 (pole_c hc) (mul_ne_zero k hx) e
  · exact (reject_au10g _ y0 y1 (pole_u hu) k e).elim
  · exact (reject_au11g _ y0 y1 (pole_u hu) (pole_c hc) k e).elim

#print axioms mb_excluded
#print axioms nab_pole
#print axioms pdb_pole
#print axioms odd_unit_away
end
end MultiplicationBudget.BReflection.Balanced
