import FirstPoleTiedCentralPair
import FirstPoleTiedClosed
import FirstPoleTiedAlpha
import FirstPoleTiedUpright

/-! Only the simultaneous double degeneration can survive the ordinary, mixed and single-pole exclusions. -/
namespace MultiplicationBudget.BReflection.Balanced
noncomputable section
set_option maxRecDepth 62000
set_option maxHeartbeats 6800000

open IsLocalRing
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {V : Valuation K Γ} {w : Fin 11 → K} {R S : K} [CharP (ResidueField V.valuationSubring) 31]

theorem no_main (units : TiedBig.Units) (unit : Central.mainInput)
    (p : Chart V false false R S w) (a : w 0=1) (o : ∃ i,V (w (oddIdx i))=1) : False := by
  have e := p.frame_at_unit (Away.main_unit units p a o)
  have ha : divide (w 1) 1 w 0=1 := by
    change w 0/1=1
    rw [div_one,a]
  obtain ⟨u,c⟩ := Central.only_constant unit e ha
  exact Compensated.no_a e ha u c

theorem no_nab (units : TiedBig.Units) (p : Chart V true false R S w)
    (a : w 0=1) (b : w 1=1) (u : V (w 7)≤1) : False := by
  have hs : S=1 := p.t
  subst S
  exact Compensated.no_a (p.frame b) a u (nab_pole units p a b u)

theorem no_pdb (units : TiedBig.Units) (p : Chart V false true R S w)
    (d : w 2=1) (b : w 1=1) (u : V (w 7)≤1) : False := by
  have hr : R=1 := p.r
  subst R
  exact Compensated.no_d (p.frame b) d p.t u (pdb_pole units p d b u)

theorem only_double (units : TiedBig.Units) (unit : Central.mainInput) {h t : Bool}
    (p : Chart V h t R S w) (direction : Direction V w h t) : h=true ∧ t=true := by
  cases direction.reduce p with
  | main a o => exact (no_main units unit p a o).elim
  | mb a b u => exact (mb_excluded units p a b u).elim
  | nab a b u => exact (no_nab units p a b u).elim
  | pdb hd hb hu => exact (no_pdb units p hd hb hu).elim
  | qtab => exact ⟨rfl,rfl⟩
  | qxab => exact ⟨rfl,rfl⟩
  | qxar => exact ⟨rfl,rfl⟩
  | qxsb => exact ⟨rfl,rfl⟩

#print axioms no_main
#print axioms no_nab
#print axioms no_pdb
#print axioms only_double
end
end MultiplicationBudget.BReflection.Balanced
