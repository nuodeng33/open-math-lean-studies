import KSFinalHlFaces

namespace KSFinal
noncomputable section
namespace Helly
open Surface CellCost Dyadic.Fermat Dyadic.Fermat.Letter

open scoped Classical

variable {a : ℕ} {ι : Type}

abbrev Best (a : ℕ) (S : Word) (n : ℕ) := IsLeast {m | Build a S m} n

variable {S T : Word} {n m : ℕ}

theorem locked (h : Build a S n) (hh : ∃t,Test t ∧ goal a S n t) : Locked (goal a S n) := by
  induction h with
  | nil => intro t _ _ _;simp [goal,signal_zero,score_zero]
  | duo _ => intro t _ _ _;simp [goal,signal_pair,score_zero]
  | face hl hn hg => exact face_lock hl hn hg hh
  | add h1 h2 h3 h4 =>
    obtain ⟨t,ht,hg⟩ := hh
    obtain ⟨hu,hv⟩ := (add_goal h1 h2 t ht).mp hg
    exact ((h3 ⟨t,ht,hu⟩).both (h4 ⟨t,ht,hv⟩)).change
      (fun u he => (add_goal h1 h2 u he).symm)
  | @erase x T m _ _ ih =>
    have he : goal a (T+pair x) m=goal a T m := by
      funext t
      rw [goal,goal,signal_add,signal_pair,add_zero]
    rw [he] at ih
    exact ih hh

theorem optimal (h : Build a S n) : Best a S n ↔ ∃ t, Test t ∧ goal a S n t := by
  constructor
  · intro he
    obtain ⟨m,t,hm,ht,_,hh⟩ := simultaneous h.live_all h.makes
    have hs := he.2 hm
    have hb := (le_abs_self _).trans (h.lower ht)
    refine ⟨t,ht,?_⟩
    rw [goal]
    omega
  rintro ⟨t,ht,hg⟩
  refine ⟨h,?_⟩
  intro k hk
  have hx := (le_abs_self _).trans (Build.lower hk ht)
  rw [goal] at hg
  omega

theorem optimal_locked (h : Best a S n) : Locked (goal a S n) := by
  have h0 : Build a S n := h.1
  exact locked h0 ((optimal h0).mp h)

theorem pair_optimum (h : Best a S n) (g : Best a T m) :
    Best a (S+T) (n+m) ↔ ∃ t, Test t ∧ goal a S n t ∧ goal a T m t := by
  have hs : Build a S n := h.1
  have ht : Build a T m := g.1
  rw [optimal (hs.add ht)]
  exact exists_congr fun t => and_congr_right (add_goal hs ht t)

end Helly
end
end KSFinal
