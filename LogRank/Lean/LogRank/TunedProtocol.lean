module

public import LogRank.TunedSamples
public import LogRank.BlendNorm

/-! Run the graded factorization method on sampled inputs with separate size bounds. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Tuned

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Jet Rounds Compression
variable {s j a z N l p v : ℕ} {f : X → Y → Bool}
set_option exponentiation.threshold 10000

open Grade Blend

variable [Fintype X] [Fintype Y] {A : ℝ}

theorem sample_fit [Nonempty Y] (h : Room p k v b)
    (hr : (Paths.signed f).rank ≤ b^p) (ha : 0 ≤ A) (he : A ≤ (b:ℝ)^k)
    (hf : Price (Paths.signed f) A) (hr' : r ≤ 2^(b^3))
    (hx : 2^depth b ≤ Fintype.card X) (hy : 2^depth b ≤ Fintype.card Y) :
    Angle.Sparse f (Grid.side (2*r) (depth b)) := by
  have hk := h.pos
  have hv := h.scale
  have hb := h.power
  have h₂ : 2 ≤ b := le_trans (by decide) h.support.big
  have hd := budget_length hk hv hb
  rw [← length_eq] at hd
  obtain ⟨d,z,hz⟩ := initial_state h hr ha he hf
  obtain ⟨V,inst,u,z',U,hC,_,hu,hW,_,hen,hrep⟩ :=
    iterate_split hk hv hb h.support hr le_rfl hd hz
  rw [Nat.zero_add] at hen
  exact sample h.support.big hr' hx hy (by omega : lastLength k k ≤ b)
    h.enough (budget_count hk hv hb) hC
    (active_fitted h₂ hu hW (fun x => (hen x).trans (allowance_final hb h₂))
      (fun x y hy => (hrep x y hy).represents))

theorem program (h : Room p k v b) (hr : (commMatrix f).rank+1 ≤ b^p)
    (ha : 0 ≤ A) (he : A ≤ (b:ℝ)^k) (hf : Price (Paths.signed f) A) :
    Computes f (b^3250) := by
  have hb := h.support.big
  have hp : p ≤ b := by have := h.support.two;omega
  have h₂ : 2 ≤ b := by omega
  have hx : (bitMatrix f).rank ≤ 2^(b^3) :=
    width_to_cap h₂ hp (Nat.le_of_succ_le hr)
  by_cases hz : (bitMatrix f).rank = 0
  · exact (computes_rank_succ f).weaken (by have := high hb 3250 (by decide);omega)
  have hh : Angle.Rule f (bitMatrix f).rank (depth b) := by
    intro l e
    exact Or.inl (sample_fit h ((Paths.signed_rank _).trans
      ((Nat.add_le_add_right (rank_pullInputs f l e) 1).trans hr))
      ha he (hf.pull l e) hx (by simp) (by simp))
  exact (Angle.sparse_protocol hh (Nat.pos_of_ne_zero hz)
    (by unfold depth;positivity) le_rfl).weaken (grid_price hb hx)

end LogRank.Tuned
