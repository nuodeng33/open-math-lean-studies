module

public import RankCompetition.NR01.RefinedGray

/-!
Except for columns separated by the two residues alone,
a stationary digit distinguishes the column from both endpoints.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical
namespace RankCompetition.NR01.Refined
variable {m n q t k r : ℕ}

variable (g : Gray q t)

theorem Gray.recover {i j : ℕ} (hi : i < q^t) (hj : j < q^t) (a : Fin t)
    (hd : ∀ b, b ≠ a → g.word i b = g.word j b)
    (he : (i : ZMod q) = j) : i = j := by
  apply g.inject i hi j hj
  have ht : ∑ b, g.word i b = ∑ b, g.word j b := by rw [g.total i hi,g.total j hj,he]
  rw [← add_sum_erase _ _ (mem_univ a),← add_sum_erase _ (g.word j) (mem_univ a)] at ht
  have hs : ∑ b ∈ univ.erase a, g.word i b = ∑ b ∈ univ.erase a, g.word j b :=
    sum_congr rfl fun b hb => hd _ (mem_erase.mp hb).1
  rw [hs] at ht
  funext b
  by_cases hb : b = a
  · rw [hb];exact add_right_cancel ht
  exact hd _ hb

theorem Gray.stationary {i j : ℕ} (hi : i+1 < q^t) (hj : j < q^t)
    (hx : i ≠ j) (hy : i+1 ≠ j)
    (he : (i : ZMod q) = j ∨ ((i+1 : ℕ) : ZMod q) = j) :
    ∃ b, g.word i b = g.word (i+1) b ∧ g.word i b ≠ g.word j b := by
  obtain ⟨a,ha⟩ := g.step _ hi
  by_contra! hn
  have hu (b : Fin t) (hb : b ≠ a) := hn b (ha b hb)
  rcases he with e|e
  · exact hx (g.recover (by omega) hj a hu e)
  exact hy (g.recover hi hj a (fun b hb => (ha b hb).symm.trans (hu b hb)) e)

end RankCompetition.NR01.Refined
