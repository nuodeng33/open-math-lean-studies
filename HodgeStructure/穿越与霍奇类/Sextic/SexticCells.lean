import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Sets

namespace Sextic

variable {Y A B C : Type*}

def Exactly (P Q R : Prop) : Prop :=
  (P ∧ ¬Q ∧ ¬R) ∨ (¬P ∧ Q ∧ ¬R) ∨ (¬P ∧ ¬Q ∧ R)

def Mobile (p : Y → A) (q : Y → B) (r : Y → C) : Prop :=
  ∀ x y, ∃ e : Y ≃ Y, e x = y ∧
    (∀ i j, p i = p j ↔ p (e i) = p (e j)) ∧
    (∀ i j, q i = q j ↔ q (e i) = q (e j)) ∧
    (∀ i j, r i = r j ↔ r (e i) = r (e j))

def Joint (p : Y → A) (q : Y → B) (r : Y → C) : Prop :=
  ∀ x y, p x = p y → q x = q y → r x = r y → x = y

def Split (p : Y → A) (q : Y → B) (r : Y → C) (a : A) (b : B) (c : C) : Prop :=
  ∀ x, Exactly (p x = a) (q x = b) (r x = c)

abbrev Cell (p : Y → A) (a : A) := {x : Y // p x = a}

variable {p : Y → A} {q : Y → B} {r : Y → C} {a : A} {b : B} {c : C}

theorem Mobile.rev (h : Mobile p q r) : Mobile p r q := by
  intro x y
  obtain ⟨e,i,j,k,l⟩ := h x y
  exact ⟨e,i,j,l,k⟩

theorem Mobile.rot (h : Mobile p q r) : Mobile q r p := by
  intro x y
  obtain ⟨e,i,j,k,l⟩ := h x y
  exact ⟨e,i,k,l,j⟩

theorem Joint.rev (h : Joint p q r) : Joint p r q :=
  fun x y i k j => h x y i j k

theorem Joint.rot (h : Joint p q r) : Joint q r p :=
  fun x y j k i => h x y i j k

theorem Split.rev (h : Split p q r a b c) : Split p r q a c b := by
  intro x
  rcases h x with ⟨u,v,w⟩|⟨u,v,w⟩|⟨u,v,w⟩
  · exact .inl ⟨u,w,v⟩
  · exact .inr (.inr ⟨u,w,v⟩)
  · exact .inr (.inl ⟨u,w,v⟩)

theorem Split.rot (h : Split p q r a b c) : Split q r p b c a := by
  intro x
  rcases h x with ⟨u,v,w⟩|⟨u,v,w⟩|⟨u,v,w⟩
  · exact .inr (.inr ⟨v,w,u⟩)
  · exact .inl ⟨v,w,u⟩
  · exact .inr (.inl ⟨v,w,u⟩)

theorem Split.apart (h : Split p q r a b c) {x : Y} (i : p x = a) : q x ≠ b := by
  rcases h x with ⟨_,v,_⟩|⟨u,_,_⟩|⟨u,_,_⟩
  · exact v
  · exact (u i).elim
  · exact (u i).elim

theorem pairDetermines (m : Mobile p q r) (j : Joint p q r)
    (h : Split p q r a b c) (hr : Nonempty (Cell r c))
    (x y : Y) (i : p x = p y) (k : q x = q y) : x = y := by
  obtain ⟨z,hz⟩ := hr
  obtain ⟨e,ex,hp,hq,hr'⟩ := m x z
  have rx : r (e x) = c := by rw [ex,hz]
  have py : p (e y) ≠ a := by
    rw [← (hp x y).mp i]
    exact h.rot.rot.apart rx
  have qy : q (e y) ≠ b := by
    rw [← (hq x y).mp k]
    exact h.rot.rot.rev.apart rx
  have ry : r (e y) = c := by
    rcases h (e y) with ⟨u,_,_⟩|⟨_,v,_⟩|⟨_,_,w⟩
    · exact (py u).elim
    · exact (qy v).elim
    · exact w
  exact j x y i k ((hr' x y).mpr (rx.trans ry.symm))

variable [Fintype Y] [DecidableEq A] [DecidableEq B] [DecidableEq C]

abbrev width (p : Y → A) (a : A) := Fintype.card (Cell p a)

theorem total (h : Split p q r a b c) :
    Fintype.card Y = width p a + width q b + width r c := by
  let f : (Cell p a ⊕ Cell q b) ⊕ Cell r c → Y :=
    Sum.elim (Sum.elim Subtype.val Subtype.val) Subtype.val
  have inj : Function.Injective f := by
    rintro ((x|x)|x) ((y|y)|y) hxy <;> change x.val = y.val at hxy
    · exact congrArg Sum.inl (congrArg Sum.inl (Subtype.ext hxy))
    · exact (h.apart x.property ((congrArg q hxy).trans y.property)).elim
    · exact (h.rev.apart x.property ((congrArg r hxy).trans y.property)).elim
    · exact (h.apart y.property ((congrArg q hxy.symm).trans x.property)).elim
    · exact congrArg Sum.inl (congrArg Sum.inr (Subtype.ext hxy))
    · exact (h.rot.apart x.property ((congrArg r hxy).trans y.property)).elim
    · exact (h.rev.apart y.property ((congrArg r hxy.symm).trans x.property)).elim
    · exact (h.rot.apart y.property ((congrArg r hxy.symm).trans x.property)).elim
    · exact congrArg Sum.inr (Subtype.ext hxy)
  have surj : Function.Surjective f := by
    intro x
    rcases h x with ⟨u,_,_⟩|⟨_,v,_⟩|⟨_,_,w⟩
    · exact ⟨.inl (.inl ⟨x,u⟩),rfl⟩
    · exact ⟨.inl (.inr ⟨x,v⟩),rfl⟩
    · exact ⟨.inr ⟨x,w⟩,rfl⟩
  simpa only [Fintype.card_sum] using (Fintype.card_congr (Equiv.ofBijective f ⟨inj,surj⟩)).symm

theorem productBound (m : Mobile p q r) (j : Joint p q r) (h : Split p q r a b c)
    (hp : Nonempty (Cell p a)) (hr : Nonempty (Cell r c)) :
    width p a * width q b ≤ width q b + width r c := by
  obtain ⟨w,hw⟩ := hp
  let e : Cell q b → (Y ≃ Y) := fun y => (m w y.val).choose
  have pe (x : Cell p a) (y : Cell q b) : p (e y x.val) = p y.val := by
    have t := (m w y.val).choose_spec
    have k : p (e y x.val) = p (e y w) := (t.2.1 x.val w).mp (x.property.trans hw.symm)
    exact k.trans (congrArg p t.1)
  let f : Cell p a × Cell q b → {x // ¬p x = a} :=
    fun u => ⟨e u.2 u.1.val, fun hh => h.apart ((pe u.1 u.2).symm.trans hh) u.2.property⟩
  have inj : Function.Injective f := by
    rintro ⟨x,y⟩ ⟨z,t⟩ eq
    have xy : e y x.val = e t z.val := congrArg Subtype.val eq
    have yy : p y.val = p t.val := (pe x y).symm.trans ((congrArg p xy).trans (pe z t))
    have same : y = t := Subtype.ext
      (pairDetermines m j h hr y.val t.val yy (y.property.trans t.property.symm))
    subst t
    exact Prod.ext (Subtype.ext ((e y).injective xy)) rfl
  have bound := Fintype.card_le_of_injective f inj
  rw [Fintype.card_prod,Fintype.card_subtype_compl,total h] at bound
  change width p a * width q b ≤ width p a + width q b + width r c - width p a at bound
  omega

theorem two (m : Mobile p q r) (j : Joint p q r) (h : Split p q r a b c)
    (hp : Nonempty (Cell p a)) (hq : Nonempty (Cell q b)) (hr : Nonempty (Cell r c)) :
    width p a ≤ 2 := by
  have w := productBound m j h hp hr
  have w' := productBound m.rev j.rev h.rev hp hq
  have hpos : 0 < width q b := Fintype.card_pos_iff.mpr hq
  apply Nat.le_of_mul_le_mul_right (c := width q b + width r c) _ (by omega)
  rw [Nat.mul_add]
  omega

theorem patterns (m : Mobile p q r) (j : Joint p q r) (h : Split p q r a b c)
    (hp : Nonempty (Cell p a)) (hq : Nonempty (Cell q b)) (hr : Nonempty (Cell r c)) :
    (width p a = 1 ∧ width q b = 1 ∧ width r c = 1 ∧ Fintype.card Y = 3) ∨
    (width p a + width q b + width r c = 4 ∧ Fintype.card Y = 4) ∨
    (width p a = 2 ∧ width q b = 2 ∧ width r c = 2 ∧ Fintype.card Y = 6) := by
  have t := total h
  have w := two m j h hp hq hr
  have v := two m.rot j.rot h.rot hq hr hp
  have u := two m.rot.rot j.rot.rot h.rot.rot hr hp hq
  have i : 0 < width p a := Fintype.card_pos_iff.mpr hp
  have k : 0 < width q b := Fintype.card_pos_iff.mpr hq
  have l : 0 < width r c := Fintype.card_pos_iff.mpr hr
  have e := productBound m j h hp hr
  have d := productBound m.rot j.rot h.rot hq hp
  have f := productBound m.rot.rot j.rot.rot h.rot.rot hr hq
  rcases (show width p a = 1 ∨ width p a = 2 by omega) with s|s <;>
    rcases (show width q b = 1 ∨ width q b = 2 by omega) with t'|t' <;>
      rcases (show width r c = 1 ∨ width r c = 2 by omega) with z|z <;>
        simp [s,t',z,t] at e d f ⊢

end Sextic
