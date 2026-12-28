module

public import ReflectionB.OpenDegree

/-! Every nonzero rational polynomial guard in the 33 parameters survives on a principal open of targets. -/
@[expose] public section
namespace MultiplicationBudget.ReflectionB
open OrderedB MvPolynomial Filter Topology
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 2000000

open Ultra

theorem guard (g : MP 33) (hg : g ≠ 0) :
    ∃ p : MP 33, p ≠ 0 ∧ ∀ y : Slots ℂ, aeval y p ≠ 0 →
      ∀ w : Slots ℂ, vec (raw w) = y → aeval w g ≠ 0 := by
  apply shrink (fun y : Slots ℂ => ∀ w : Slots ℂ, vec (raw w) = y → aeval w g ≠ 0)
  intro ι u y hy
  by_contra h
  have hbad : ∀ᶠ i in u, ∃ w, vec (raw w) = y i ∧ aeval w g = 0 := by
    filter_upwards [Ultrafilter.eventually_not.mpr h] with i hi
    push Not at hi
    exact hi
  have pick (i) (hi : ∃ w, vec (raw w) = y i ∧ aeval w g = 0) :
      ∃ w, vec (raw w) = y i ∧ aeval w g = 0 := hi
  choose! w hw using pick
  have he := hbad.mono (fun i hi => hw i hi)
  have hout : vec (raw (pack u w)) = pack u y := by
    rw [pack_outputs];exact (pack_eq u).mpr (he.mono fun i hi => hi.1)
  apply hg
  apply algebraicIndependent_iff.mp (raw_independent (pack u w) (hout.symm ▸ hy))
  rw [pack_eval]
  exact (eq_iff u (y := 0)).mpr (he.mono fun i hi => hi.2)

theorem rational_dense {p : MP 33} (h : p ≠ 0) :
    IsOpen {x : Slots ℝ | aeval x p ≠ 0} ∧ Dense {x : Slots ℝ | aeval x p ≠ 0} := by
  refine ⟨?_,independent_dense.mono ?_⟩
  · have hh (y : Slots ℝ) : aeval y p =
        eval y (MvPolynomial.map (algebraMap ℚ ℝ) p) := by rw [aeval_def,eval_map]
    simp only [hh]
    exact isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const
  intro y hy
  exact fun e => h (algebraicIndependent_iff.mp hy p e)

theorem generic_parity :
    ∃ p : MP 33, p ≠ 0 ∧ IsOpen {x : Slots ℝ | aeval x p ≠ 0} ∧
      Dense {x : Slots ℝ | aeval x p ≠ 0} ∧
      ∀ x : Slots ℝ, aeval x p ≠ 0 →
        Finite (Fiber (up x)) ∧ Finite (Fiber x) ∧ Nat.card (Fiber (up x)) = N ∧
          Nat.card (Fiber x) % 2 = N % 2 := by
  obtain ⟨p,hp,h⟩ := generic_degree
  refine ⟨p,hp,(rational_dense hp).1,(rational_dense hp).2,fun x hx => ?_⟩
  have he : aeval (up x) p ≠ 0 := by
    rw [up,← natural_eval]
    exact fun e => hx (Complex.ofReal_injective (e.trans (map_zero Complex.ofRealHom).symm))
  exact (h _ he).elim from_geometric

end
end MultiplicationBudget.ReflectionB
