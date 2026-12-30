import KSFinalCcRun

namespace KSFinal
noncomputable section
namespace CellCost
open Dyadic.Fermat Dyadic.Fermat.Letter

variable {a : ℕ}

variable {S T : Word} {p q u v : Counts a}

theorem sum_delta (p : Counts a) : (∑ i, p i • delta i)=p := by
  funext k
  rw [Finset.sum_apply,Finset.sum_eq_single k]
  · simp [Pi.smul_apply,delta]
  · intro i _ h
    simp [Pi.smul_apply,delta,h]
  intro h
  exact (h (Finset.mem_univ k)).elim

theorem run_output (p q : Counts a) : Run a (output p q) p q := by
  have hh (i : Key a) :
      Run a (p i • gate i false + q i • gate i true) (p i • delta i) (q i • delta i) := by
    simpa only [smul_zero,add_zero,zero_add] using
      (((Run.pos i).scale (p i)).add ((Run.neg i).scale (q i)))
  simpa only [sum_delta,output] using Run.total hh

theorem Pad.run (h : Pad a S) : Run a S 0 0 := by
  induction h with
  | nil => exact .nil
  | duo hx => exact .duo hx
  | add _ _ h1 h2 => simpa only [add_zero] using h1.add h2

theorem Pad.remove (h : Pad a T) (g : Run a (S+T) p q) : Run a S p q := by
  induction h generalizing S with
  | nil => rwa [add_zero] at g
  | duo hx => exact .erase hx g
  | add _ _ h1 h2 =>
    rw [← add_assoc] at g
    exact h1 (h2 g)

theorem Plan.run (h : Plan S p q) : Run a S p q := by
  obtain ⟨A,B,hA,hB,e⟩ := h
  apply hA.remove
  rw [e]
  simpa only [add_zero] using (run_output p q).add hB.run

theorem run_iff_plan : Run a S p q ↔ Plan S p q :=
  ⟨Run.plan,Plan.run⟩

theorem live_run (hl : ∀ x∈S, live a x) : Makes a S ↔ ∃ p q, Run a S p q := by
  refine ⟨fun h => ?_,?_⟩
  · obtain ⟨p,q,hp⟩ := plan_of_makes hl h
    exact ⟨p,q,hp.run⟩
  rintro ⟨p,q,hp⟩
  exact hp.makes

end CellCost
end
end KSFinal
