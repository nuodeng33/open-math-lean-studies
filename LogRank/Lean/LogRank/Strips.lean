module

public import LogRank.Extraction
public import LogRank.RowCodesReduced
public import LogRank.Criteria

/-!
One message selects a member of a library of row sets.
Within each member the continuation may use an unrelated protocol.
-/

@[expose] public section
set_option autoImplicit false

namespace LogRank
open LogRankConjecture

variable {X Y : Type} {h d k q : ℕ}

theorem swap_protocol (P : Protocol X Y) :
    ∃ Q : Protocol Y X, Q.depth = P.depth ∧ Q.eval = Function.swap P.eval := by
  induction P with
  | leaf a => exact ⟨.leaf a, rfl, rfl⟩
  | sendLeft g next ih =>
    choose Q hd he using ih
    refine ⟨.sendRight g Q, ?_, ?_⟩
    · simp only [Protocol.depth, hd]
    · funext y x
      exact congrFun (congrFun (he (g x)) y) x
  | sendRight g next ih =>
    choose Q hd he using ih
    refine ⟨.sendLeft g Q, ?_, ?_⟩
    · simp only [Protocol.depth, hd]
    · funext y x
      exact congrFun (congrFun (he (g y)) y) x

theorem Computes.swap {f : X → Y → Bool} (h : Computes f d) : Computes (Function.swap f) d := by
  obtain ⟨P, rfl, hp⟩ := h
  obtain ⟨Q, hq, he⟩ := swap_protocol P
  exact ⟨Q, he, hq.trans_le hp⟩

def strip (f : X → Y → Bool) (s : Finset X) : s → Y → Bool :=
  fun x y => f x y

def Thin (f : X → Y → Bool) (q : ℕ) (s : Finset X) : Prop :=
  (bitMatrix (strip f s)).rank ≤ q

private theorem extend_strip (f : X → Y → Bool) (s : Finset X) (hs : Computes (strip f s) d) :
    ∃ P : Protocol X Y, P.depth ≤ d ∧ ∀ x ∈ s, ∀ y, P.eval x y = f x y := by
  classical
  by_cases hn : s.Nonempty
  · let _ : Nonempty ↥s := hn.to_subtype
    obtain ⟨P, he, hd⟩ := hs.pullInputs (Function.invFun (Subtype.val : ↥s → X)) id
    refine ⟨P, hd, fun x hx y => ?_⟩
    have h : Function.invFun (Subtype.val : ↥s → X) x = ⟨x, hx⟩ :=
      Function.leftInverse_invFun Subtype.val_injective (⟨x, hx⟩ : ↥s)
    rw [he]
    exact congrArg (fun v => strip f s v y) h
  · exact ⟨.leaf false, Nat.zero_le _, fun x hx => (hn ⟨x,hx⟩).elim⟩

theorem Library.compute [Fintype X] {P : Finset X → Prop}
    (hl : Library P Finset.univ k) (hk : k ≤ 2 ^ h) (f : X → Y → Bool)
    (hs : ∀ s, P s → Computes (strip f s) d) : Computes f (h+d) := by
  classical
  cases isEmpty_or_nonempty X with
  | inl _ => exact ⟨.leaf false, funext fun x => isEmptyElim x, Nat.zero_le _⟩
  | inr hx =>
    obtain ⟨F,hF,hP,hcover⟩ := hl
    have choice (x : X) : ∃ s : ↥F, x ∈ s.val := by
      obtain ⟨s,hs',hm⟩ := hcover x (Finset.mem_univ _)
      exact ⟨⟨s,hs'⟩,hm⟩
    choose msg hm using choice
    let _ : Nonempty ↥F := hx.map msg
    choose go hd he using fun s : ↥F => extend_strip f s.val (hs s.val (hP s.val s.property))
    have hb : Fintype.card ↥F ≤ 2 ^ h := by rw [Fintype.card_coe]; exact hF.trans hk
    obtain ⟨Q, hq, eq⟩ := sendLeft hb msg go hd
    exact ⟨Q, funext fun x => funext fun y => (eq x y).trans (he _ x (hm x) y), hq⟩

theorem Extracts.compute [Fintype X] {P : Finset X → Prop}
    (he : Extracts P k) (hk : 0 < k) {t : ℕ} (ht : Fintype.card X < 2 ^ t)
    (hb : k * t ≤ 2 ^ h) (f : X → Y → Bool)
    (hs : ∀ s, P s → Computes (strip f s) d) : Computes f (h+d) :=
  (he.library (s := Finset.univ) (t := t) hk (by simpa using ht)).compute hb f hs

/-- On one fixed side, every subfamily contains a dense set with low
rank, measured with *all* opposite inputs still present. -/
def Direction (f : X → Y → Bool) (q k : ℕ) : Prop :=
  Extracts (Thin f q) k ∨ Extracts (Thin (Function.swap f) q) k

/-- One universal step with arbitrary rank and cost bounds at the next level. -/
theorem Direction.compute [Fintype X] [Fintype Y] {f : X → Y → Bool}
    (hs : Direction f q k) (hk : 0 < k) {t : ℕ} (hx : Fintype.card X < 2 ^ t)
    (hy : Fintype.card Y < 2 ^ t) (hb : k * t ≤ 2 ^ h)
    (step : ∀ (U V : Type) [Fintype U] [Fintype V] (g : U → V → Bool),
      (bitMatrix g).rank ≤ q → Computes g d) :
    Computes f (h+d) := by
  rcases hs with hl | hr
  · exact hl.compute hk hx hb f (fun s hthin => step _ _ _ hthin)
  · exact (hr.compute hk hy hb (Function.swap f) (fun s hthin => step _ _ _ hthin)).swap

end LogRank
