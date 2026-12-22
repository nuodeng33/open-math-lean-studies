module

public import StructureCompetition.BinaryForms.Annihilator

/-! Exact falling factorial in the iterated test and the remaining real roots of the critical form. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d n : ℕ} {S T : Finset ℝ} {a : ℝ → ℝ} {P : ℝ[X]}

theorem RootMass.stage (h : RootMass (traceForm d (rotor d (mixture d S a))) n)
    (ht : T.card≤d) :
    RootMass (traceForm (d-T.card)
      (BinaryForms.stage (d-T.card) S T a (d.descFactorial T.card))) (n-T.card) := by
  induction T using Finset.induction_on with
  | empty => simpa [stage_start] using h
  | @insert q T hn ih =>
    rw [Finset.card_insert_of_notMem hn] at ht ⊢
    let u := d-(T.card+1)
    have he : d-T.card=u+1 := by unfold u;omega
    have hh := ih (by omega)
    rw [he] at hh
    have hv := hh.sweep (stage_form _ _ _ _ _) q
    rw [stage_step hn, Nat.sub_sub] at hv
    rw [Nat.descFactorial_succ,Nat.cast_mul,he]
    exact hv

theorem RootMass.remaining (h : RootMass (traceForm d (rotor d (mixture d S a))) n)
    (hs : S.card≤d) :
    RootMass (traceForm (d-S.card) (mixture (d-S.card) S
      (fun t => -(d.descFactorial S.card:ℝ)*a t*deriv (kernelFactor S) t))) (n-S.card) := by
  simpa only [stage_finish] using h.stage hs

theorem LocalMaximum.real_mass (hm : LocalMaximum d P) (hn : Nonconstant d P) (hd : 2≤d) :
    RootMass (traceForm d (rotor d P)) d := by
  have hf : (critical d P).Finite := (direction_count hm.1.rotor (rotor_ne_zero hm.1 hn)).1
  have hc := hm.critical_count hn hd
  rw [Set.ncard_eq_toFinset_card _ hf] at hc
  refine RootMass.of_orders (S := hf.toFinset) (w := fun _ => 1) (a := -(π/2))
    (fun x hx => ?_) (fun x hx => ⟨(hf.mem_toFinset.mp hx).2,trivial⟩) (by simp [hc])
  rw [←period_chart]
  exact (hf.mem_toFinset.mp hx).1

end
end StructureCompetition.BinaryForms
