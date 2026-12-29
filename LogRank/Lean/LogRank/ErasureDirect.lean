module

public import LogRank.ErasureLibrary

/-! A single list of actual coordinates is sufficient for sending labels on the full table. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Erasure

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Greedy
variable {z a s j : ℕ} {f : X → Y → Bool}

variable [Fintype X] [Fintype Y]

theorem Few.direct (h : Few f 0 r z) (hr : (commMatrix f).rank ≤ r) :
    Computes f (z+1) := by
  apply computes_column_count
  obtain ⟨l,hl⟩ := row_separator (Function.swap f)
  let P := patterns f 0 l
  let w (a : Set.range (Function.swap f)) : Finset (Fin (bitMatrix (Function.swap f)).rank) :=
    univ.filter fun i => a.val (l i) = true
  have hw (a) : w a ∈ P := by
    obtain ⟨y,hy⟩ := a.property
    exact mem_patterns.mpr ⟨y,fun _ => rfl,by unfold w; rw [← hy];rfl⟩
  have hi : Function.Injective (fun a => (⟨w a,hw a⟩ : ↥P)) := by
    rintro ⟨_,⟨x,rfl⟩⟩ ⟨_,⟨y,rfl⟩⟩ he
    apply Subtype.ext
    apply (hl x y).mpr
    intro i
    have hh : word f l x = word f l y := congrArg Subtype.val he
    change f (l i) x = f (l i) y
    exact Bool.eq_iff_iff.mpr (by rw [← mem_word,← mem_word,hh])
  exact (Fintype.card_le_of_injective _ hi).trans
    ((Fintype.card_coe P).trans_le (h ((swap_rank f).trans_le hr) l))

theorem Menu.direct (h : Menu f 0 d z) (hr : (commMatrix f).rank ≤ r) :
    detCommComplexity f ≤ z+height r*d+1 :=
  (Few.direct (Menu.few h r) hr).cost_le

theorem Small.direct (h : Small f 0 d) (hr : (commMatrix f).rank ≤ r) :
    detCommComplexity f ≤ height r*d+1 :=
  (Few.direct (Small.few h r) hr).cost_le

end LogRank.Erasure
