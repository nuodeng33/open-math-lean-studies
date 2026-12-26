module

public import PolygonXC.ShareBlock
public import PolygonXC.ShareGap

/-!
# A width bound for comparable rows

After one column per shared label we use five residual generators per block, three more
per block on each side for slopes in gaps, and one constant column. Both constructions
use the same fixed set of rows, and the slope of the test line selects the coefficients.
-/

@[expose] public section
set_option autoImplicit false

namespace PolygonXC

/-- The two dictionaries together use at most one generator per label and eleven per
block, plus the single constant generator. -/
theorem Share.width {I K U : Type} [LinearOrder I] [LinearOrder K] [Fintype K] [Fintype U]
    (p : Axis I) (q : Frame I K) (row : K × U → I) (α : K × U → ℝ)
    (hr : ∀ u, q.Has u.1 (row u)) (ha : Share.Scales p q row α) {N : ℕ}
    (hN : Fintype.card U + 11 * Fintype.card K + 1 ≤ N) :
    Width (fun u l ↦ lowerSlack p.x p.y (row u) l) N := by
  obtain ⟨A, hA⟩ := Share.interior_dictionary p q row α hr ha
  obtain ⟨B, hB⟩ := Share.gap_dictionary p q row hr
  refine (A.join B).width ?_ (fun l ↦ ?_)
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
    omega
  · by_cases h : ∃ i, p.s (q.L i 2) ≤ l.1.1 ∧ l.1.1 ≤ p.s (q.R i 2)
    · exact (hA l h).left B
    · exact (hB l h).right A

theorem patch_bound : PatchBound := by
  intro n m k x y s b hc hs hb hcomp
  let p : Axis (Fin n) := ⟨x, y, s, hc.mono, hs.1, hs.2⟩
  let q : Frame (Fin n) (Fin k) :=
    { L := fun i j ↦ b i j ⊥
      R := fun i j ↦ b i j ⊤
      strict := fun i j ↦ hb.inside i j bot_lt_top
      next := fun i j j' h ↦ hb.between i j j' h ⊤ ⊥
      apart := fun i i' h j j' ↦ hb.apart i i' h j j' ⊤ ⊥ }
  let row : Fin k × Fin (m + 2) → Fin n := fun u ↦ b u.1 2 u.2
  have hr (u : Fin k × Fin (m + 2)) : q.Has u.1 (row u) :=
    ⟨(hb.inside u.1 2).monotone bot_le, (hb.inside u.1 2).monotone le_top⟩
  choose β hβ hcmp using hcomp
  let α : Fin k × Fin (m + 2) → ℝ := fun u ↦ β u.2 u.1
  have ha : Share.Scales p q row α :=
    ⟨fun u ↦ hβ u.2 u.1, fun i u r h ↦ hcmp u.2 i u.1 r h⟩
  exact Share.width p q row α hr ha (by simp only [Fintype.card_fin]; omega)

end PolygonXC
