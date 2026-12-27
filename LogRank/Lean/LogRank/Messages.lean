module

public import LogRank.Protocol

/-! A bounded finite alphabet is implemented with actual bit queries. -/

@[expose] public section
set_option autoImplicit false

namespace LogRank
open LogRankConjecture

variable {X Y Z I : Type}

private theorem send_bits (read : X → Y → Z)
    (send : (Z → Bool) → (Bool → Protocol X Y) → Protocol X Y)
    (hsend : ∀ p next x y, (send p next).eval x y = (next (p (read x y))).eval x y)
    (hdepth : ∀ p next, (send p next).depth = 1 + max (next false).depth (next true).depth)
    {h d : ℕ} (msg : Z → Fin h → Bool) (go : (Fin h → Bool) → Protocol X Y)
    (bound : ∀ i, (go i).depth ≤ d) :
    ∃ P : Protocol X Y, P.depth ≤ h + d ∧
      ∀ x y, P.eval x y = (go (msg (read x y))).eval x y := by
  induction h with
  | zero =>
    let v : Fin 0 → Bool := Fin.elim0
    refine ⟨go v, by simpa using bound v, fun x y => ?_⟩
    rw [Subsingleton.elim (msg (read x y)) v]
  | succ h ih =>
    have step (b : Bool) := ih (fun z => Fin.tail (msg z))
      (fun s => go (Fin.cons b s)) (fun s => bound _)
    choose next hn he using step
    refine ⟨send (fun z => msg z 0) next, ?_, fun x y => ?_⟩
    · rw [hdepth]
      have := max_le (hn false) (hn true)
      omega
    · rw [hsend, he]
      exact congrArg (fun u => (go u).eval x y) (Fin.cons_self_tail (msg (read x y)))

private theorem send_finite [Fintype I] [Nonempty I] (read : X → Y → Z)
    (send : (Z → Bool) → (Bool → Protocol X Y) → Protocol X Y)
    (hsend : ∀ p next x y, (send p next).eval x y = (next (p (read x y))).eval x y)
    (hdepth : ∀ p next, (send p next).depth = 1 + max (next false).depth (next true).depth)
    {h d : ℕ} (hc : Fintype.card I ≤ 2 ^ h)
    (msg : Z → I) (go : I → Protocol X Y) (bound : ∀ i, (go i).depth ≤ d) :
    ∃ P : Protocol X Y, P.depth ≤ h + d ∧
      ∀ x y, P.eval x y = (go (msg (read x y))).eval x y := by
  obtain ⟨e⟩ : Nonempty (I ↪ (Fin h → Bool)) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Fintype.card_fun] using hc)
  obtain ⟨P, hd, he⟩ := send_bits read send hsend hdepth
    (fun z => e (msg z)) (fun w => go (Function.invFun e w)) (fun w => bound _)
  exact ⟨P, hd, fun x y => (he x y).trans
    (congrArg (fun i => (go i).eval x y) (Function.leftInverse_invFun e.injective _))⟩

theorem sendLeft [Fintype I] [Nonempty I] {h d : ℕ} (hc : Fintype.card I ≤ 2 ^ h)
    (msg : X → I) (go : I → Protocol X Y) (bound : ∀ i, (go i).depth ≤ d) :
    ∃ P : Protocol X Y, P.depth ≤ h + d ∧
      ∀ x y, P.eval x y = (go (msg x)).eval x y :=
  send_finite (fun x _ => x) Protocol.sendLeft (by intros; rfl) (by intros; rfl)
    hc msg go bound

theorem sendRight [Fintype I] [Nonempty I] {h d : ℕ} (hc : Fintype.card I ≤ 2 ^ h)
    (msg : Y → I) (go : I → Protocol X Y) (bound : ∀ i, (go i).depth ≤ d) :
    ∃ P : Protocol X Y, P.depth ≤ h + d ∧
      ∀ x y, P.eval x y = (go (msg y)).eval x y :=
  send_finite (fun _ y => y) Protocol.sendRight (by intros; rfl) (by intros; rfl)
    hc msg go bound

theorem computes_direct [Fintype X] {h : ℕ} (hc : Fintype.card X ≤ 2 ^ h)
    (f : X → Y → Bool) : Computes f (h + 1) := by
  cases isEmpty_or_nonempty X with
  | inl he => exact ⟨.leaf false, funext fun x => isEmptyElim x, Nat.zero_le _⟩
  | inr he =>
    obtain ⟨P, hd, hp⟩ := sendLeft hc id
      (fun x => Protocol.sendRight (f x) Protocol.leaf) (d := 1) (by intro; exact le_rfl)
    exact ⟨P, funext fun x => funext fun y => hp x y, hd⟩

theorem computes_min [Fintype X] (f : X → Y → Bool) : Computes f (detCommComplexity f) :=
  Nat.sInf_mem (s := {d | Computes f d})
    ⟨_, computes_direct (Nat.lt_two_pow_self (n := Fintype.card X)).le f⟩

theorem computes_iff [Fintype X] (f : X → Y → Bool) {d : ℕ} :
    Computes f d ↔ detCommComplexity f ≤ d := by
  refine ⟨Computes.cost_le, fun h => ?_⟩
  obtain ⟨P, hf, hd⟩ := computes_min f
  exact ⟨P, hf, hd.trans h⟩

end LogRank
