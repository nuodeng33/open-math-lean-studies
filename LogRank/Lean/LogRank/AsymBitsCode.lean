module

public import LogRank.AsymBitsBase

/-! A choice of continuation from a finite alphabet uses only bits
of the choosing party. The other party's budget is preserved. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Asym

open Finset LogRankConjecture
open scoped Classical
variable {X Y I : Type} {a b c d t k h q r B : ℕ} {f : X → Y → Bool}

theorem Within.const (w : Bool) : Within (fun (_ : X) (_ : Y) => w) a b :=
  ⟨.leaf w,rfl,Nat.zero_le _,Nat.zero_le _⟩

private theorem send_word (msg : X → Fin h → Bool)
    (g : (Fin h → Bool) → X → Y → Bool) (hg : ∀ i, Within (g i) a b)
    (he : ∀ x y, g (msg x) x y = f x y) : Within f (h+a) b := by
  induction h generalizing f with
  | zero =>
    let v : Fin 0 → Bool := Fin.elim0
    have h : f = g v := by
      funext x y
      rw [← he,Subsingleton.elim (msg x) v]
    rw [h,zero_add]
    exact hg _
  | succ h ih =>
    let F (c : Bool) (x : X) (y : Y) := g (Fin.cons c (Fin.tail (msg x))) x y
    have hw (c : Bool) : Within (F c) (h+a) b :=
      ih (fun x => Fin.tail (msg x)) (fun u => g (Fin.cons c u)) (fun _ => hg _)
        (fun _ _ => rfl)
    choose P hP hp hq using hw
    refine ⟨.sendLeft (fun x => msg x 0) P,?_,?_,?_⟩
    · funext x y
      rw [Protocol.eval,hP]
      unfold F
      rw [Fin.cons_self_tail,he]
    · change 1 + max _ _ ≤ _
      have := max_le (hp false) (hp true)
      omega
    exact Nat.zero_add _ |>.trans_le (max_le (hq false) (hq true))

theorem choose_left [Fintype I] (hc : Fintype.card I ≤ 2^h)
    (msg : X → I) (g : I → X → Y → Bool) (hg : ∀ i, Within (g i) a b)
    (he : ∀ x y, g (msg x) x y = f x y) : Within f (h+a) b := by
  obtain ⟨e⟩ : Nonempty (I ↪ (Fin h → Bool)) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Fintype.card_fun] using hc)
  let z := Function.extend e g (fun _ _ _ => false)
  refine send_word (e ∘ msg) z ?_ ?_
  · intro i
    by_cases h : ∃ j, e j = i
    · obtain ⟨j,rfl⟩ := h
      rw [show z (e j) = g j from e.injective.extend_apply ..]
      exact hg _
    unfold z
    rw [Function.extend_apply' _ _ _ h]
    exact Within.const _
  intro x y
  rw [Function.comp_apply,show z (e (msg x)) = g (msg x) from e.injective.extend_apply ..]
  exact he x y

theorem direct [Fintype X] [Fintype Y] (hr : (commMatrix f).rank ≤ a) : Within f a 1 := by
  have h : Fintype.card (Set.range f) ≤ 2^a :=
    (row_card f).trans (Nat.pow_le_pow_right (by decide) (by rwa [matrix_eq] at hr))
  rw [← Nat.add_zero a]
  refine choose_left h (Set.rangeFactorization f) (fun i _ y => i.val y) ?_ (fun _ _ => rfl)
  intro i
  exact ⟨.sendRight i.val Protocol.leaf,rfl,le_rfl,le_rfl⟩

end LogRank.Asym
