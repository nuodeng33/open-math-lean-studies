import RankCompetition.TR05.JetTerminalNetWitness
import RankCompetition.TR05.JetTerminalNetStrip
import RankCompetition.TR05.JetBelow
import RankCompetition.TR05.Grouped

/-!
A multi-receiver test without a dimension cutoff. It includes a closed strip at the unbalanced end of the three-way problem.
-/

set_option autoImplicit false
noncomputable section
open Module Finset NLA.Statements.TR06 NLA.TR06.Segre
open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
open scoped Classical

namespace RankCompetition.TR05.Jet
open Plane
variable {d r : ℕ} {n : Fin d → ℕ} {S : Finset (Fin d)}

variable {v : Fin 3 → ℕ}

theorem of_network (hn : ∀ i, 2 ≤ v i) (hr : 2 ≤ r)
    (hg : GenericComplexIdentifiable v r) (T : Three (univ : Finset (Fin 3)))
    (hy : v T.y ≤ v T.z) {m : ℕ} (hm : r ≤ m)
    (ht : ∃ D : Terminal.Net (Fin (v T.x)), D.Valid (v T.y) (v T.z) m) :
    InfiniteMean v r ∧ FiniteAngularMean v r := by
  obtain ⟨D,H⟩ := ht
  let p : Entry v := fun i => ⟨0,by have := hn i;omega⟩
  let B := MaxAxis.flip23 (MaxAxis.flip12 T)
  obtain ⟨f,hf⟩ := Terminal.Net.witness B p (hn T.y) hy (Equiv.refl _) H
  apply below le_rfl hn hr hg H.pos (hm.trans_eq H.count.symm) _ f
  · rwa [H.count]
  rw [H.count]
  exact H.fewer

/-- For A ≤ B ≤ C, let R = ⌊ABC/(A+B+C-2)⌋.
The condition below uses R, even when only a smaller rank is identifiable. -/
theorem near_limit (hn : ∀ i, 2 ≤ v i) (hr : 2 ≤ r)
    (hg : GenericComplexIdentifiable v r) (T : Three (univ : Finset (Fin 3)))
    (ha : 4≤v T.x) (hx : v T.x≤v T.y) (hy : v T.y≤v T.z)
    (hs : let A := v T.x; let B := v T.y; let C := v T.z
          (A-1)*(A*B-A*B*C/(A+B+C-2)) ≤ A*(A+B-4)) :
    InfiniteMean v r ∧ FiniteAngularMean v r := by
  rcases le_or_gt r (v T.z) with h|h
  · exact one_large_dichotomy le_rfl hn hr hg T.z h
  have hu := ambient le_rfl hn hr hg
  rw [(MaxAxis.three_dims v T).1,(MaxAxis.three_dims v T).2,
    show 1+((v T.x-1)+(v T.y-1)+(v T.z-1))=v T.x+v T.y+v T.z-2 by omega] at hu
  have ht := (Nat.le_div_iff_mul_le (by omega : 0 < v T.x+v T.y+v T.z-2)).mpr hu
  exact of_network hn hr hg T hy ht
    (Terminal.Net.strip ha hx hy (h.trans_le ht) (Nat.div_mul_le_self _ _) hs)

end RankCompetition.TR05.Jet
