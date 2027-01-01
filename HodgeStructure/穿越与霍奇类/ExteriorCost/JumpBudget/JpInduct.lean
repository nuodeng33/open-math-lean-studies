import JpBudget

noncomputable section

open Finset Classical
namespace Jump

variable {d cap N : ℕ} {I : Type}

def Legal (d : ℕ) (s : Finset I) (w : I → Atom) : Prop :=
  ∀ i ∈ s, Atom.regular d (w i)

def Vanishes (s : Finset I) (w : I → Atom) : Prop :=
  (∑ i ∈ s, (w i).mask) = 0

def Primitive (s : Finset I) (w : I → Atom) : Prop :=
  ∀ t : Finset I, t ⊆ s → 0 < t.card → t.card < s.card → ¬ Vanishes t w

def Rec (d cap N : ℕ) : Prop :=
  ∀ {I : Type} (s : Finset I) (w : I → Atom), s.card < N → Legal d s w →
      Vanishes s w → Fill d cap (budget s.card) (∑ i ∈ s, (w i).cash)

theorem split_off {s : Finset I} {w : I → Atom} (ih : Rec d cap s.card)
    (ok : Legal d s w) (zero : Vanishes s w) (notP : ¬ Primitive s w) :
    Fill d cap (budget s.card) (∑ i ∈ s, (w i).cash) := by
  unfold Primitive at notP
  push Not at notP
  obtain ⟨t,ts,pos,lt,h⟩ := notP
  have sn := card_sdiff_add_card_eq_card ts
  have l : Vanishes (s \ t) w := by
    unfold Vanishes at h zero ⊢
    have g := sum_sdiff ts (f:=fun i => (w i).mask)
    rwa [h,zero,add_zero] at g
  have fill₁ := ih t w lt (fun i hit => ok i (ts hit)) h
  have fill₂ := ih (s \ t) w (by omega) (fun i hi => ok i (mem_sdiff.mp hi).1) l
  have z := (fill₂.plus fill₁).inc (budget_join _ _)
  rwa [sn, sum_sdiff ts] at z

theorem combine {s t : Finset I} {w v : I → Atom} (ih : Rec d cap N)
    (len : s.card+t.card < N)
    (ok : Legal d s w) (ok' : Legal d t v)
    (zero : (∑ i ∈ s, (w i).mask) + (∑ i ∈ t, (v i).mask) = 0) :
    Fill d cap (budget (s.card+t.card))
      ((∑ i ∈ s, (w i).cash) + ∑ i ∈ t, (v i).cash) := by
  have leg : Legal d (s.disjSum t) (Sum.elim w v) := by
    rintro (i|i) hi
    · exact ok _ (by simpa using hi)
    · exact ok' _ (by simpa using hi)
  have van : Vanishes (s.disjSum t) (Sum.elim w v) := by
    simpa [Vanishes,sum_disjSum] using zero
  have h := ih _ _ (by simpa using len : (s.disjSum t).card < N) leg van
  simpa [sum_disjSum] using h

end Jump
