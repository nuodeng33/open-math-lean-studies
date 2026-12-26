module

public import RankCompetition.NR01.ShadowDefective
public import RankCompetition.NR01.ShadowLinear

/-!
# A hidden vertex is necessary below the linear bound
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

variable {V T : Submodule ℝ (Fin r → ℝ)} [NeZero n] {p : Pair n r} {i : Fin n}


theorem Facing.simple (h : Facing p V T) (hn : 3 ≤ n)
    (hv : Fintype.card (Points (normal p V) p.base) = n)
    (hv' : Fintype.card (Points (normal p.flip T) p.flip.base) = n) :
    ∀ v : Points (normal p V) p.base, BasisSet (normal p V) (active v.val) := by
  have hd := h.defective_size hn
  rw [hv,hv',Nat.sub_self,mul_zero,add_zero] at hd
  have he : defective p V = ∅ := card_eq_zero.mp (by omega)
  obtain ⟨e,hs⟩ := h.left.selected hn
  have surj : Function.Surjective e :=
    ((Fintype.bijective_iff_injective_and_card e).mpr
      ⟨e.injective,by rw [Fintype.card_fin,hv]⟩).2
  intro v
  obtain ⟨i,rfl⟩ := surj v
  rw [hs.corner h.left hn (fun x _ => surj x) _ (hs i)]
  exact (not_defective.mp (by rw [he]; exact notMem_empty _)).2

/-- Full visibility forces the linear lower bound, with no assumption
about the active counts, simplicity or divisibility of the order. -/
theorem visible_linear (p : Pair n r) (hn : 35 ≤ n)
    (hv : Fintype.card (Points p.bigDir p.base) = n)
    (hv' : Fintype.card (Points p.flip.dir p.flip.base) = n) : n+2 ≤ 2*r := by
  have h3 : 3 ≤ n := by omega
  exact full_projection_linear p hn ((facing_big p).simple h3 hv hv') hv
    ((facing_small p.flip).simple h3 hv' hv) hv'

theorem visible_lower (p : Pair n r) (hn : 35 ≤ n)
    (hv : Fintype.card (Points p.bigDir p.base) = n)
    (hv' : Fintype.card (Points p.flip.dir p.flip.base) = n) : prediction n ≤ r :=
  from_linear hn (visible_linear p hn hv hv')

theorem hidden_vertex (p : Pair n r) (hn : 35 ≤ n) (hr : 2*r < n+2) :
    n < Fintype.card (Points p.bigDir p.base) ∨ n < Fintype.card (Points p.flip.dir p.flip.base) := by
  by_contra! h
  obtain ⟨e,_⟩ := p.big_reps (by omega)
  have hle : n ≤ Fintype.card (Points p.bigDir p.base) := by
    simpa using Fintype.card_le_of_embedding e
  exact hr.not_ge (visible_linear p hn (le_antisymm h.1 hle)
    (le_antisymm h.2 (p.flip.count_le (by omega))))

theorem hidden_below_prediction (p : Pair n r) (hn : 35 ≤ n) (hr : r < prediction n) :
    n < Fintype.card (Points p.bigDir p.base) ∨ n < Fintype.card (Points p.flip.dir p.flip.base) :=
  hidden_vertex p hn (lt_of_not_ge fun h => hr.not_ge (from_linear hn h))
end RankCompetition.NR01.Odd.Cubic
