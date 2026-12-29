module

public import LogRank.FrontierResult

/-! Exact original squares of side two to the power n up to a leading threshold of twice the square root of communication cost. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Frontier

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Sample
variable {a j s u v N L D : ℕ}


variable [Fintype X] [Fintype Y] {f : X → Y → Bool}

theorem quarter (ha : Evasive.Avoid f n) (hn : 0 < n) :
    4*detCommComplexity f ≤ n^2 + 68000*n*width n := by
  have hk : (commMatrix f).rank ≤ 2^n := (lt_of_not_ge (fun h => Evasive.big hn h ha)).le
  exact_mod_cast (sensitive ha hn).trans (ceiling hk hn)

/-- All positions are distinct on each side. The selected entries are unchanged. -/
theorem witness (hn : 0 < n)
    (hd : n^2+68000*n*(height n+12) < 4*detCommComplexity f) :
    ∃ (l : Fin (2^n) ↪ X) (e : Fin (2^n) ↪ Y),
      detCommComplexity (fun i j => f (l i) (e j)) = n+1 := by
  have h : ¬ Evasive.Avoid f n := fun ha => hd.not_ge (quarter ha hn)
  unfold Evasive.Avoid at h
  push Not at h
  obtain ⟨l,e,he⟩ := h
  exact ⟨l,e,le_antisymm (Evasive.upper _) he⟩

end LogRank.Frontier
