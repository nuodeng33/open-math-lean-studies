module

public import LogRank.OneColorPanels

/-! One flag for each party suffices before a single index is
sent. When neither flag is set the answer is the opposite color. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Panels

open Finset LogRankConjecture
variable {X Y I Z : Type} {f : X → Y → Bool} {b : Bool}
  {m n d k r h s t : ℕ}

theorem option_message (A : Fin m → Finset X) :
    ∃ p : X → Option (Fin m),
      (∀ x i, p x = some i → x ∈ A i) ∧ (∀ x, p x = none → ¬ ∃ i, x ∈ A i) := by
  classical
  refine ⟨fun x => if h : ∃ i, x ∈ A i then some h.choose else none,?_,?_⟩
  · intro x i he
    dsimp only at he
    split at he
    next h => exact Option.some.inj he ▸ h.choose_spec
    contradiction
  intro x he h
  simp [h] at he

theorem choose_branch [NeZero m] (p : X → Option (Fin m)) (L : Fin m → Protocol X Y)
    (hh : m ≤ 2^h) (hl : ∀ i, (L i).depth ≤ d) :
    ∃ P : Protocol X Y, P.depth ≤ h+d ∧
      ∀ x y i, p x = some i → P.eval x y = (L i).eval x y := by
  obtain ⟨P,hp,he⟩ := sendLeft (show Fintype.card (Fin m) ≤ 2^h by simpa using hh)
    (fun x => (p x).getD 0) L hl
  exact ⟨P,hp,fun x y i hi => by rw [he,hi];rfl⟩

theorem lift_strip (A : Finset X) (hc : Computes (strip f A) d) :
    ∃ P : Protocol X Y, P.depth ≤ d ∧ ∀ x ∈ A, ∀ y, P.eval x y = f x y := by
  classical
  by_cases ha : A.Nonempty
  · let _ : Nonempty ↥A := ha.to_subtype
    obtain ⟨P,he,hp⟩ := hc.pullInputs (Function.invFun (Subtype.val : ↥A → X)) id
    refine ⟨P,hp,fun x hx y => ?_⟩
    have h : Function.invFun (Subtype.val : ↥A → X) x = ⟨x,hx⟩ :=
      Function.leftInverse_invFun Subtype.val_injective (⟨x,hx⟩ : ↥A)
    simp only [he,h];rfl
  exact ⟨.leaf false,Nat.zero_le _,fun x hx => False.elim (ha ⟨x,hx⟩)⟩

theorem respond [NeZero m] (A : Fin m → Finset X)
    (hh : m ≤ 2^h) (ha : ∀ i, Computes (strip f (A i)) d) :
    ∃ (u : X → Bool) (P : Protocol X Y), P.depth ≤ h+d ∧
      (∀ x y, u x = true → P.eval x y = f x y) ∧
      (∀ x, u x = false → ¬ ∃ i, x ∈ A i) := by
  obtain ⟨p,hp,hn⟩ := option_message A
  choose L hl he using fun i => lift_strip _ (ha i)
  obtain ⟨P,hd,hv⟩ := choose_branch p L hh hl
  refine ⟨fun x => (p x).isSome,P,hd,fun x y h => ?_,fun x h => hn x (by simpa using h)⟩
  obtain ⟨i,hi⟩ := Option.isSome_iff_exists.mp h
  exact (hv x y i hi).trans (he _ _ (hp x i hi) _)

theorem Switches.step (hs : Switches f b m s) (hh : m ≤ 2^h)
    (hl : ∀ A, Thin f s A → Computes (strip f A) d)
    (hr : ∀ B, Thin (Function.swap f) s B → Computes (strip (Function.swap f) B) d) :
    Computes f (h+2+d) := by
  obtain ⟨A,B,hA,hB,hc⟩ := hs
  cases isEmpty_or_nonempty (Fin m) with
  | inl he =>
    refine ⟨.leaf (!b),funext fun x => funext fun y => ?_,Nat.zero_le _⟩
    change (!b) = f x y
    have hn : f x y ≠ b := by
      intro h
      rcases hc x y h with ⟨i,_⟩|⟨i,_⟩ <;> exact isEmptyElim i
    cases b <;> cases hu : f x y <;> simp_all
  | inr he =>
    let _ : NeZero m := ⟨by have := (Classical.choice he).isLt; omega⟩
    obtain ⟨u,P,hp,hx,hu⟩ := respond A hh fun i => hl _ (hA i)
    obtain ⟨v,Q,hq,hy,hv⟩ := respond B hh fun i => hr _ (hB i)
    obtain ⟨R,hd,hr⟩ := swap_protocol Q
    refine ⟨.sendLeft u (fun c => if c then P else .sendRight v
      (fun t => if t then R else .leaf (!b))),funext fun x => funext fun y => ?_,?_⟩
    · cases h₁ : u x
      · cases h₂ : v y
        · have hn : f x y ≠ b := fun h => (hc x y h).elim (hu _ h₁) (hv _ h₂)
          simp [Protocol.eval,h₁,h₂]
          revert hn
          cases b <;> cases f x y <;> simp
        simp [Protocol.eval,h₁,h₂,hr,Function.swap,hy y x h₂]
      simp [Protocol.eval,h₁,hx x y h₁]
    simp only [Protocol.depth,Bool.false_eq_true,↓reduceIte]
    omega

end LogRank.Panels
