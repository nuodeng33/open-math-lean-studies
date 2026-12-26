module

public import RankCompetition.NR01.ShadowMargin

/-!
# Two small vertex deficits are incompatible
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Cubic

open Gon

variable {n : ℕ}

open Slice

variable {r d : ℕ} {W : Submodule ℝ (Fin r → ℝ)} {b : Fin r → ℝ}

variable {K : ℕ} [NeZero n]

theorem margin_bound (p : Pair n r) (hn : 74 ≤ n) (hr : 2*r < n+2)
    (hs : K ≤ n+3) (hu : 2*((r+1)*(K-n)) < n)
    (hd : 1 ≤ d) (ht : d ≤ r) (hd' : d ≤ 7) (ht' : r+1-d ≤ 7)
    (h : Margin p.bigDir p.base d K) (h' : Margin p.flip.dir p.flip.base (r+1-d) K) :
    False := by
  have h3 : 3 ≤ n := by omega
  obtain ⟨e,_⟩ := p.big_reps h3
  have hle : n ≤ Fintype.card (Points p.bigDir p.base) := by
    simpa using Fintype.card_le_of_embedding e
  have hle' := p.flip.count_le h3
  have hL (hp : n < Fintype.card (Points p.bigDir p.base))
      (hf : Fintype.card (Points p.flip.dir p.flip.base) = n) : False := by
    obtain ⟨hl,hex⟩ := h.higher (by omega)
    have hc := asymmetric (side_big p) (side_small p.flip) (by omega) h.dim h'.dim
      hd ht hd' ht' hl.simple hl.pairs hex hf
    have h1 := Nat.mul_le_mul hd' (show Fintype.card (Points p.bigDir p.base) - n ≤ 3 by
      have := hl.upper;omega)
    change n ≤ 2*(d*(Fintype.card (Points p.bigDir p.base)-n)) +
      19*(singular p.flip.dir p.flip.base).card at hc
    have := h'.limited
    omega
  have hR (hp : n < Fintype.card (Points p.flip.dir p.flip.base))
      (hf : Fintype.card (Points p.bigDir p.base) = n) : False := by
    obtain ⟨hl,hex⟩ := h'.higher (by omega)
    have hdL : finrank ℝ (normal p.flip.flip p.enlarged) = r+1-(r+1-d) := by
      rw [show r+1-(r+1-d) = d by omega]
      exact h.dim
    have hc := asymmetric (side_small p.flip) (side_big p) (by omega) h'.dim hdL
      (by omega) (by omega) ht' (by omega) hl.simple hl.pairs hex hf
    have h1 := Nat.mul_le_mul ht' (show Fintype.card (Points p.flip.dir p.flip.base) - n ≤ 3 by
      have := hl.upper;omega)
    change n ≤ 2*((r+1-d)*(Fintype.card (Points p.flip.dir p.flip.base)-n)) +
      19*(singular p.bigDir p.base).card at hc
    have := h.limited
    omega
  have both : n < Fintype.card (Points p.bigDir p.base) ∧
      n < Fintype.card (Points p.flip.dir p.flip.base) := by
    rcases hidden_vertex p (by omega) hr with hh|hh
    · exact ⟨hh,hle'.lt_of_ne (fun e => hL hh e.symm)⟩
    exact ⟨hle.lt_of_ne (fun e => hR hh e.symm),hh⟩
  obtain ⟨h₁,_⟩ := h.higher (by omega)
  obtain ⟨h₂,_⟩ := h'.higher (by omega)
  have he := h₁.combined h₂ (by omega) (by omega) (by omega) hd ht
    le_rfl (fun _ hz => ⟨p.flip.subset_enlarged hz.1,hz.2⟩)
    (fun i => ⟨(p.big_normalized h3 _).mpr
      ⟨p.subset_enlarged (p.H_mem i),p.mass_H h3 i⟩,p.h_nn i⟩) (p.flip.H_feasible h3)
  rw [← add_mul,show d+(r+1-d) = r+1 by omega] at he
  exact hu.not_ge he

end RankCompetition.NR01.Odd.Cubic
