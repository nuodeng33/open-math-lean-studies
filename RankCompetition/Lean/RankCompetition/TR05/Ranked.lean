module

public import RankCompetition.TR05.Sections
public import Mathlib.Data.Fin.VecNotation

/-!
All numerical input to a collision certificate is reflected by Boolean
tests on ordinary natural numbers and lists. The resulting certificate
has a geometric interpretation on every larger format.
-/

@[expose] public section
set_option autoImplicit false
open Finset RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
namespace RankCompetition.TR05.Radix

variable {d a h k : ℕ} {n : Fin d → ℕ} {m : Fin a → ℕ}

def valid (m : Fin a → ℕ) (π : Fin h → Fin a) (x : Positions h k)
    (rows : List (List (Fin h))) : Bool :=
  decide (0 < h) && balanced m π &&
  (List.finRange k).all (fun i => (List.finRange h).all fun j => decide (0 < x i j)) &&
    rows.all (fun s => decide (2 ≤ s.length) && decide (s.map π).Nodup)

def Ranked (m : Fin a → ℕ) (k : ℕ) : Prop :=
  ∃ (h : ℕ) (π : Fin h → Fin a) (x : Positions h k) (rows : List (List (Fin h))),
    0 < h ∧ balanced m π = true ∧ (∀ i j, 0 < x i j) ∧
      (∀ s ∈ rows, 2 ≤ s.length ∧ (s.map π).Nodup) ∧ Independent x rows

theorem ranked {B : ℕ} {x : Positions h k} {π : Fin h → Fin a}
    {rows : List (List (Fin h))} {cert : List ProofRow}
    (h₁ : valid m π x rows = true) (h₂ : passed B x rows cert = true) : Ranked m k := by
  simp only [valid,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,
    List.mem_finRange,forall_const] at h₁
  obtain ⟨⟨⟨hp,hb⟩,hx⟩,hr⟩ := h₁
  exact ⟨_,π,x,rows,hp,hb,hx,hr,independent_of_passed
    (fun _ h => List.Nodup.of_map _ (hr _ h).2) h₂⟩

theorem Ranked.realize {I : Type} [DecidableEq I] (h : Ranked m k)
    (p : Full n) (H : Labels I) (f : Fin a ↪ Fin d)
    (hn : ∀ i, m i ≤ n (f i)) (hs : H.s.card ≤ k)
    (hc : Nonempty (Coord p univ)) :
    ∃ y : I → Coord p univ → ℝ, ∀ z t, Data (chart p univ) H y z t →
      (z H.a = 0 ∧ z H.b = 0 ∧ t H.b = 0) ∧ ∀ i ∈ H.s, t i = 0 ∧ z i = 0 := by
  classical
  obtain ⟨l,π,x,rows,hh,hb,hx,hr,hi⟩ := h
  obtain ⟨τ,ht⟩ := placement p hb f hn hh hr
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥H.s ≤ Fintype.card (Fin k) by simpa)
  let y (i : I) : Coord p univ → ℝ := if h : i ∈ H.s then
    fun c => x (e ⟨i,h⟩) (τ c) else if i = H.a then 1 else 0
  have ha : y H.a = 1 := by simp [y,H.ha]
  have hz : y H.b = 0 := by simp [y,H.hb,H.ne.symm]
  have ho (i : ↥H.s) (c) : y i c = (x (e i) (τ c) : ℝ) := by simp [y,i.property]
  have hn' (i : ↥H.s) (c) : y i c ≠ 0 := by rw [ho];exact Nat.cast_ne_zero.mpr (hx _ _).ne'
  refine ⟨y,?_⟩
  intro z t hd
  have at_coord (c) : z H.b c = 0 ∧ ∀ i ∈ H.s, t i = 0 ∧ z i c = 0 := by
    obtain ⟨g,hg,he,hm⟩ := ht c
    obtain ⟨hh',hr'⟩ := kill_high hi hm e hz ha
      (fun i j => by rw [ho,hg]) hn' hd
    rw [← he]
    exact ⟨hh' _,fun i h => ⟨(hr' i h).1,(hr' i h).2 _⟩⟩
  have he : z H.b = 0 := funext fun c => (at_coord c).1
  have hh' (i) (h : i ∈ H.s) : t i = 0 ∧ z i = 0 :=
    ⟨((at_coord hc.some).2 i h).1,funext fun c => ((at_coord c).2 i h).2⟩
  obtain ⟨h₁,h₂⟩ := kill_low hd he hh'
  exact ⟨⟨h₂,he,h₁⟩,hh'⟩

end RankCompetition.TR05.Radix
