module

public import LogRank.SubtableExtend

/-! Any protocol on the sampled table extends to a patch with the same depth on the original table. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Subtable

open Finset Matrix LogRankConjecture Relay
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable {f : X → Y → Bool} {l : Fin m → X} {e : Fin m → Y}
    {S T : Finset (Fin m)} {a : Bool}

variable [Fintype X] [Fintype Y]

theorem extend (hr : (commMatrix f).rank+1 ≤ d)
    (P : Protocol (Fin m) (Fin m)) (hd : P.depth ≤ c)
    (he : ∀ i ∈ S, ∀ j ∈ T, P.eval i j = f (l i) (e j)) :
    Extends f l e S T d c := by
  induction P generalizing S T c with
  | leaf a => exact constant (a := a) hr (fun i hi j hj => (he i hi j hj).symm) c
  | sendLeft g p ih =>
    rw [Protocol.depth] at hd
    cases c with
    | zero => omega
    | succ k =>
      apply Extends.swap (f := Function.swap f)
      apply combine g
      intro b
      have hb : (p b).depth ≤ k := by cases b <;> omega
      apply Extends.swap
      apply ih b hb
      intro i hi j hj
      obtain ⟨hi,hb'⟩ := mem_filter.mp hi
      simpa only [Protocol.eval,hb'] using he i hi j hj
  | sendRight g p ih =>
    rw [Protocol.depth] at hd
    cases c with
    | zero => omega
    | succ k =>
      apply combine g
      intro b
      have hb : (p b).depth ≤ k := by cases b <;> omega
      apply ih b hb
      intro i hi j hj
      obtain ⟨hj,hb'⟩ := mem_filter.mp hj
      simpa only [Protocol.eval,hb'] using he i hi j hj

theorem full (hr : (commMatrix f).rank+1 ≤ d)
    (hc : Computes (fun i j => f (l i) (e j)) c) :
    Extends f l e univ univ d c := by
  obtain ⟨P,he,hp⟩ := hc
  exact extend hr P hp (fun i _ j _ => congrFun (congrFun he i) j)

end LogRank.Subtable
