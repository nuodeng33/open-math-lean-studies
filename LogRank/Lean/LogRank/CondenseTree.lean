module

public import LogRank.CondenseSplit

/-! A depth-c sample protocol extends to a depth-c rectangle using the rank of the host only at the root. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Condense

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable {f : X → Y → Bool} {w : Word X Y m} {K : Box X Y}
  {S T : Finset (Fin m)} {p : Rule X Y m}

theorem refine_box (P : Protocol (Fin m) (Fin m)) (hp : P.depth ≤ c)
    (he : ∀ i ∈ S, ∀ j ∈ T, P.eval i j = sample f w i j)
    (h : Contains w S T K) (hr : (commMatrix (portion f K)).rank ≤ d) :
    ∃ p ∈ choices f m d, Contains w S T (p w K) ∧
      (commMatrix (portion f (p w K))).rank ≤ 2^c := by
  have hc : Computes (Subtable.cut (sample f w) S T) c := by
    obtain ⟨Q,hq,hh⟩ := pull_protocol P (Subtype.val : S → _) (Subtype.val : T → _)
    exact ⟨Q,funext fun i => funext fun j =>
      (hh i j).trans (he _ i.property _ j.property),hq.trans_le hp⟩
  obtain ⟨a,ha,hu,ht⟩ := trim h hr true
  exact ⟨a,ha,hu,ht.trans hc.rank_le⟩

theorem extend (P : Protocol (Fin m) (Fin m)) (hp : P.depth ≤ c)
    (he : ∀ i ∈ S, ∀ j ∈ T, P.eval i j = sample f w i j)
    (h : Contains w S T K) (hr : (commMatrix (portion f K)).rank ≤ d) :
    Works f w K S T c d := by
  induction P generalizing K S T c d with
  | leaf a => exact constant h hr (a := a) (fun i hi j hj => (he i hi j hj).symm)
  | sendLeft g q ih =>
    obtain ⟨p,hp',⟨hu,hv⟩,hr'⟩ := refine_box _ hp he h hr
    rw [Protocol.depth] at hp
    cases c with
    | zero => omega
    | succ k =>
      apply row_split (p := p) hp' g
      intro b
      refine ih b (by cases b <;> omega) ?_ ⟨fun i hi => hu i (mem_filter.mp hi).1,hv⟩ hr'
      intro i hi j hj
      obtain ⟨hi,hb⟩ := mem_filter.mp hi
      simpa only [Protocol.eval,hb] using he i hi j hj
  | sendRight g q ih =>
    obtain ⟨p,hp',⟨hu,hv⟩,hr'⟩ := refine_box _ hp he h hr
    rw [Protocol.depth] at hp
    cases c with
    | zero => omega
    | succ k =>
      apply column_split (p := p) hp' g
      intro b
      refine ih b (by cases b <;> omega) ?_ ⟨hu,fun j hj => hv j (mem_filter.mp hj).1⟩ hr'
      intro i hi j hj
      obtain ⟨hj,hb⟩ := mem_filter.mp hj
      simpa only [Protocol.eval,hb] using he i hi j hj

end LogRank.Condense
