module

public import RankCompetition.NR01.TransferScaleRank
public import RankCompetition.NR01.TransferScaleSeats

/-! Index an arbitrary triple with its private term first.
The principal subproblem includes every row and every column
of the given polygon. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real Finset
open scoped Classical Matrix

namespace RankCompetition.NR01.Transfer.Scale
open Incidence

variable {n r : ℕ} {X : Fin r → Term n} {B : Finset (Fin r)}

def uFrame (X : Fin r → Term n) (φ : Fin 3 ≃ ↥B) := fun j => (X (φ j)).u

def vFrame (X : Fin r → Term n) (φ : Fin 3 ≃ ↥B) := fun j => (X (φ j)).v

def Start (U : Fin 3 → Profile n) := ∃ i, 0 < U 0 i ∧ ∀ j, j ≠ 0 → U j i = 0

lemma rotate {U : Fin n → Fin r → ℝ} (hu : ∀ i l, 0 ≤ U i l) (hb : B.card = 3)
    {i} (ha : (localSupport U B i).card = 1) :
    ∃ φ : Fin 3 ≃ ↥B, Start (fun j t => U t (φ j)) := by
  obtain ⟨l,hl⟩ := card_eq_one.mp ha
  have hmem : l ∈ localSupport U B i := by rw [hl];simp
  obtain ⟨hl',hpos⟩ := mem_filter.mp hmem
  let k : B := ⟨l,hl'⟩
  let e := (B.equivFinOfCardEq hb).symm
  let φ := (Equiv.swap (0 : Fin 3) (e.symm k)).trans e
  have hh : φ 0 = k := by simp [φ]
  refine ⟨φ,i,?_,?_⟩
  · change 0 < U i (φ 0)
    rw [hh]
    exact (hu i l).lt_of_ne hpos.symm
  intro j hj
  by_contra! h
  have hm : (φ j).val ∈ localSupport U B i := mem_filter.mpr ⟨(φ j).property,h⟩
  rw [hl,mem_singleton] at hm
  exact hj (φ.injective ((Subtype.ext hm : φ j = k).trans hh.symm))

lemma first (hn : 3 ≤ n) (h : Gives X) (hb : B.card = 3)
    (hc : 2*Incidence.room (r-3) < n) :
    ∃ φ : Fin 3 ≃ ↥B, Start (uFrame X φ) ∨ Start (vFrame X φ) := by
  let U := fun i l => (X l).u i
  let V := fun j l => (X l).v j
  have hu (i l) : 0 ≤ U i l := (X l).un i
  have hv (j l) : 0 ≤ V j l := (X l).vn j
  have hp := Incidence.count hn hu hv
    (mul_pos (by norm_num : (0:ℝ)<2) (Odd.Gon.cos_pos hn)) h hb
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (anchors U V B).card by omega)
  rcases (mem_filter.mp hi).2 with ha|ha
  · obtain ⟨φ,hφ⟩ := rotate hu hb ha
    exact ⟨φ,.inl hφ⟩
  obtain ⟨φ,hφ⟩ := rotate hv hb ha
  exact ⟨φ,.inr hφ⟩

lemma assemble (X : Fin r → Term n) (φ : Fin 3 ≃ ↥B) :
    block X B = (Matrix.of (uFrame X φ))ᵀ * Matrix.of (vFrame X φ) := by
  ext i j
  have hh := φ.sum_comp (fun l : B => (X l).val i j)
  exact (sum_subtype B (fun _ => Iff.rfl) (fun l => (X l).val i j)).trans hh.symm

lemma block_rank (hn : 3 ≤ n) (h : Gives X) (hm : Exact n r) (hb : B.card = 3) :
    (block X B).rank = 3 := by
  refine le_antisymm ?_ (block_lower hn h hm hb)
  let φ := (B.equivFinOfCardEq hb).symm
  rw [assemble X φ]
  exact (Matrix.rank_mul_le_right _ _).trans
    ((Matrix.rank_le_card_height _).trans_eq (Fintype.card_fin 3))

end RankCompetition.NR01.Transfer.Scale
