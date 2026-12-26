module

public import RankCompetition.NR01.TransferArcGraph

/-! When every active site has at least two neighbors, no
edge spanning a half circle or less has an interior active site. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace RankCompetition.NR01.Transfer.Arc

variable {E : ℕ → ℕ → Prop} {x y z n : ℕ} {w : ℕ → ℝ}

lemma Shortest.walk (s : Shortest E x y) (h : Ordered E)
    (hz : Active E z) (hl : x < z) (hr : z < y) (hp : z%2 ≠ y%2) :
    OddWalk E z y := by
  suffices he : ∀ d z : ℕ, y-z=d → Active E z → x<z → z<y → z%2 ≠ y%2 → OddWalk E z y from
    he _ _ rfl hz hl hr hp
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro z hd hz hl hr hp
    obtain ⟨t,ht,h₁⟩ := (s.neighbors h hz hl hr).2
    have h₂ := h.incr _ _ ht
    by_cases he : t = y
    · exact OddWalk.one (he ▸ ht)
    obtain ⟨a,ha,h₃⟩ :=
      (s.neighbors h ⟨_,Or.inr ht⟩ (hl.trans h₂) (h₁.lt_of_ne he)).2
    have h₄ := h.incr _ _ ha
    have h₅ := h.parity _ _ ht
    have h₆ := h.parity _ _ ha
    exact OddWalk.step ht ha (ih (y-a) (by omega) a rfl ⟨_,Or.inr ha⟩ (by omega) (by omega) (by omega))

lemma Shortest.bypass (s : Shortest E x y) (h : Ordered E) :
    ∃ a b, E x a ∧ E a b ∧ OddWalk E b y := by
  let H := fun i => Active E i ∧ x < i ∧ i < y
  have he : ∃ i, H i := s.middle
  let a := Nat.find he
  obtain ⟨ha,hl,hr⟩ := Nat.find_spec he
  obtain ⟨⟨z,hz,hz'⟩,⟨b,hb,hb'⟩⟩ := s.neighbors h ha hl hr
  have h₁ := h.incr _ _ hz'
  have h₂ := h.incr _ _ hb
  have hz₀ : z = x := by
    by_contra hne
    have h₃ : H z := ⟨⟨_,Or.inl hz'⟩,by omega,h₁.trans hr⟩
    exact h₁.not_ge (Nat.find_min' he h₃)
  subst z
  have h₄ := h.parity _ _ hz'
  have h₅ := h.parity _ _ hb
  have h₆ := h.parity _ _ s.edge
  exact ⟨_,_,hz',hb,s.walk h ⟨_,Or.inr hb⟩ (by omega) (by omega) (by omega)⟩

theorem Band.empty_arc (m : Band n E w) (ho : Odd n) (h : Ordered E)
    (he : E x y) (hy : y ≤ x+n) : ¬Inside E x y := by
  intro hi
  let H := fun d => ∃ a b, E a b ∧ Inside E a b ∧ b-a = d
  have hh : ∃ d, H d := ⟨_,x,y,he,hi,rfl⟩
  obtain ⟨a,b,hab,hi',hd⟩ := Nat.find_spec hh
  have hs : Shortest E a b := by
    refine ⟨hab,hi',?_⟩
    intro c d hc ht
    rw [hd]
    exact Nat.find_min' hh ⟨c,d,hc,ht,rfl⟩
  have hu := hs.best x y he hi
  obtain ⟨_,_,h₁,h₂,h₃⟩ := hs.bypass h
  exact m.no_bypass ho (by omega) hab h₁ h₂ h₃

end RankCompetition.NR01.Transfer.Arc
