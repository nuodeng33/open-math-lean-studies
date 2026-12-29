module

public import LogRank.EvasiveBook

/-! A single selection of original labels has maximum depth, full rank, both one-sided rank bounds, both panel lower bounds and both robust menu gaps. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Evasive

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}


open BlockLift

structure Joint (r n : ℕ) (F : Fin (2^n) → Fin (2^n) → Bool) : Prop where
  rank : (commMatrix F).rank = r
  depth : detCommComplexity F = n+1
  sides : Both F r 8
  localRank : ∀ (a : Bool) (k d : ℕ), 2*k ≤ r → (d+1)*r ≤ 2^n → ¬ Panels.Family F a d k
  competition : ∀ (a : Bool) (d : ℕ), 0 < d → (d+1)*r ≤ 2^n → SwitchGap F a d

theorem joint {F : Fin (2^n) → Fin (2^n) → Bool} (hr : 2 ≤ r) (hm : r ≤ 2^n)
    (hf : (commMatrix F).rank = r) (h : Both F r 8) : Joint r n F :=
  ⟨hf,maximal (f := F) (a := id) (e := id) hf ⟨h.1,hf⟩ ⟨h.2,(swap_rank F).trans hf⟩ hr hm,
    h,fun _ _ _ hk hd => panels h hf hr hk hd,fun a _ hd he => gap h hf hr a hd he⟩

theorem restriction [Fintype X] [Fintype Y] (f : X → Y → Bool) (hf : (commMatrix f).rank = r)
    (hr : 2 ≤ r) (hm : r ≤ 2^n) (h : ¬ Direction f (Sparse.retain 8 r) (2^fee 8 n)) :
    ∃ (u : Fin (2^n) ↪ X) (v : Fin (2^n) ↪ Y),
      Joint r n (fun i j => f (u i) (v j)) := by
  obtain ⟨a,e,he,hs⟩ := packed hf hr hm (by decide : 2 ≤ 8) h
  exact ⟨a,e,joint hr hm he hs⟩

end LogRank.Evasive
