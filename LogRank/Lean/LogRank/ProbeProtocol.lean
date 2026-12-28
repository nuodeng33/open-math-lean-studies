module

public import LogRank.ProbeVolume

/-! The actual graph problem uses a short ordinary interactive
protocol, with no restriction on the order of the two speakers. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Contexts.Probes

open Finset Address Selector
variable {J K : Type} [Fintype J] [Fintype K] [DecidableEq J]
  {n q s d m r : ℕ}

open LogRankConjecture

abbrev Label (n : ℕ) := Bool × Option (Fin n)

def label (x : Point n q) : Label n :=
  (x.1,x.2.elim (fun _ => none) (fun z => some z.1))

variable [NeZero q]

def value (i : Fin n) (x : Point n q) : Fin q :=
  x.2.elim (fun w => w i) (fun _ => 0)

def applyAt (u : Fin q) (x : Point n q) : Bool :=
  x.2.elim (fun _ => false) (fun z => z.2 u)

theorem final_read (i : Fin n) :
    Computes (fun x y : Point n q => applyAt (value i x) y) (height q + 1) := by
  obtain ⟨P,hp,he⟩ := sendLeft
    (show Fintype.card (Fin q) ≤ 2^(height q) by simpa using (lt_two_height q).le)
    (value (q := q) i)
    (fun u => Protocol.sendRight (applyAt (n := n) u) Protocol.leaf)
    (d := 1) (fun _ => le_rfl)
  exact ⟨P,funext fun x => funext fun y => he x y,hp⟩

theorem finish (a b : Label n) :
    ∃ P : Protocol (Point n q) (Point n q), P.depth ≤ height q+1 ∧
      ∀ x y, label x = a → label y = b → P.eval x y = graph x y := by
  obtain ⟨a,i⟩ := a
  obtain ⟨b,j⟩ := b
  by_cases he : a = b
  · refine ⟨.leaf true,Nat.zero_le _,fun x y hx hy => ?_⟩
    simp only [label,Prod.mk.injEq] at hx hy
    simp [graph,Protocol.eval,hx.1,hy.1,he]
  cases i with
  | none =>
    cases j with
    | none =>
      refine ⟨.leaf false,Nat.zero_le _,fun x y hx hy => ?_⟩
      obtain ⟨u,p|p⟩ := x <;> obtain ⟨v,w|w⟩ := y <;>
        simp [label] at hx hy
      simp [graph,across,Protocol.eval,hx,hy,he]
    | some j =>
      obtain ⟨P,hp,hd⟩ := final_read (q := q) j
      refine ⟨P,hd,fun x y hx hy => ?_⟩
      rw [hp]
      obtain ⟨u,p|p⟩ := x <;> obtain ⟨v,w|w⟩ := y <;>
        simp [label] at hx hy
      simp [graph,across,hx,hy.1,hy.2,he,value,applyAt]
  | some i =>
    cases j with
    | none =>
      obtain ⟨P,hp,hd⟩ := (final_read (q := q) i).swap
      refine ⟨P,hd,fun x y hx hy => ?_⟩
      rw [hp]
      obtain ⟨u,p|p⟩ := x <;> obtain ⟨v,w|w⟩ := y <;>
        simp [label] at hx hy
      simp [Function.swap,graph,across,hx.1,hx.2,hy,he,value,applyAt]
    | some j =>
      refine ⟨.leaf true,Nat.zero_le _,fun x y hx hy => ?_⟩
      obtain ⟨u,p|p⟩ := x <;> obtain ⟨v,w|w⟩ := y <;>
        simp [label] at hx hy
      simp [graph,across,Protocol.eval]

def bits (n q : ℕ) := height (2*(n+1)) + (height (2*(n+1)) + (height q+1))

theorem short (n q : ℕ) [NeZero q] :
    Computes (graph (n := n) (q := q)) (bits n q) := by
  have h : Fintype.card (Label n) ≤ 2^(height (2*(n+1))) := by
    simpa [Label] using (lt_two_height (2*(n+1))).le
  choose P hp he using finish (n := n) (q := q)
  choose T ht hv using fun a => sendRight h label (P a) (hp a)
  obtain ⟨U,hu,hw⟩ := sendLeft h label T ht
  refine ⟨U,funext fun x => funext fun y => ?_,hu⟩
  rw [hw,hv,he _ _ _ _ rfl rfl]

end LogRank.Contexts.Probes
