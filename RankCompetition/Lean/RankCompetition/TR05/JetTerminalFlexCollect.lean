module

public import RankCompetition.TR05.JetTerminalFlexFixed
public import RankCompetition.TR05.JetTerminalNetParts

/-!
Separate what can be read before choosing the passive radial blocks.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

namespace Terminal
open Circuit Polynomial RankCompetition.TR05.Group
variable {I A B : Type} {N u k L a b d r : ℕ}
namespace Net
variable [Fintype I] {D : Net I} {i : I} {Q : ↥(D.F i) → Finset (Fin a)}
    {w v : Seed (Fin a) B} {Y : ↥(D.inputs i) → ℕ → B}
    {z : I → Seed (Fin a) B} {o : Fin a}

structure LayoutAt (D : Net I) (i : I) (a : ℕ) (Q : ↥(D.F i) → Finset (Fin a))
    (w : Seed (Fin a) B) (o : Fin a) : Prop where
  disjoint : ∀ t t' x, x ∈ Q t → x ∈ Q t' → x ≠ o → t=t'
  low : ∀ t x, x ∈ Q t → D.low a i ≤ x.val
  common : ∀ p<D.n i, upto (dx w) p o = if p=0 then 1 else 0
  hit : ∀ x : Fin a, D.low a i ≤ x.val → ∃ p<D.n i, ∀ y : Fin a,
    D.low a i ≤ y.val → upto (dx w) p y = basisPoint x y
  vanish : 0<D.rem a i → ∀ x : Fin a, D.low a i ≤ x.val →
    upto (dx w) (D.n i-1) x = 0

theorem LayoutAt.full (h : D.LayoutAt i a Q w o) (f : D.Fixed i w v Y Q z) :
    front (D.extra i a z) = ⊤ := by
  have hm := (D.extra_read i a z).core
  have hw : mask i z i = w := (mask_self i z).trans f.source
  apply Marked.full (Q:=Q) (z:=w) (o:=o)
  refine ⟨f.ticket a,h.disjoint,?_,h.common,?_,?_⟩
  · intro s x hx
    obtain ⟨p,hp,he⟩ := h.hit x (h.low _ _ hx)
    exact ⟨p,hp,fun t y hy => he y (h.low t y hy)⟩
  · intro p hp q
    by_cases hv : D.rem a i = 0
    · rw [← f.source]
      exact D.plain_front i z hv p hp q
    have hz := hm.arrive (f.ticket a)
      (by rw [hw];exact fun s x hx => h.vanish (by omega) _ (h.low s x hx)) p hp q
    rwa [hw] at hz
  intro s p hp
  have hh := hm.initial s p hp
  rw [hw] at hh
  exact ⟨_,hh,rfl⟩

theorem LayoutAt.read (h : D.LayoutAt i a Q w o) (hu : 0<D.rem a i)
    (d : Fin (D.rem a i-1) → ℕ) (hd : ∀ l, 1 ≤ d l ∧ d l+1 < D.n i)
    (hz : ∀ l, ∀ x : Fin a, D.low a i ≤ x.val → upto (dx w) (D.n i-1-d l) x = 0)
    (l : Index (D.n i) (D.rem a i)) : piece w (D.n i) d l ∈ D.frozen i a w v Y Q := by
  intro y f
  have he : mask i y i = w := (mask_self i y).trans f.source
  have hn : 0<D.n i := by unfold rem at hu;omega
  have hw := (D.extra_read i a y).core.pieces (f.ticket a)
    (by rw [he];exact fun s x hx => h.vanish hu _ (h.low s x hx)) hn d hd
    (by rw [he];exact fun m s x hx => hz m x (h.low s x hx)) l
  rwa [he] at hw

theorem frozen_radial (p : ℕ) (hp : p<D.n i) :
    line w p ∈ D.frozen i a w v Y Q := by
  intro y f
  rw [← f.source]
  exact (D.extra_read i a y).radial i p hp

end Net

end Terminal

end RankCompetition.TR05.Jet
