import RankCompetition.TR05.JetTerminalNetMain
import RankCompetition.TR05.JetTerminalNetLastUniform

/-!
Divisibility windows. All ranks through an admissible numerical test use the same top witness.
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

theorem cyclic_interval (hn : ∀ i, 2 ≤ v i) (hr : 2 ≤ r)
    (hg : GenericComplexIdentifiable v r) (T : Three (univ : Finset (Fin 3)))
    (ha : 3≤v T.x) (hx : v T.x≤v T.y) (hy : v T.y≤v T.z)
    {m G : ℕ} (hm : r ≤ m)
    (hd : m*(v T.x+v T.y+v T.z-2) ≤ v T.x*v T.y*v T.z)
    (hw : let A := v T.x; let B := v T.y; let H := A*B-m-A
          1≤G ∧ G+1<A ∧ A ∣ (G+2)*m ∧ G*H+2*A ≤ m ∧ m ≤ (G+1)*H+A ∧
          (A*(A-G-1) ≤ A*B-m ∨ A ∣ m) ∧
          (2≤G ∨ A ∣ m ∨ (G+2<A ∧ m<(G+1)*H+A))) :
    InfiniteMean v r ∧ FiniteAngularMean v r := by
  rcases le_or_gt r (v T.z) with h|h
  · exact one_large_dichotomy le_rfl hn hr hg T.z h
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := hw
  exact of_network hn hr hg T hy hm
    (Terminal.periodic_strip ha hx hy (h.trans_le hm) hd h₁ h₂ h₃ h₄ h₅ h₆ h₇)

/-- The upper rank test may be any multiple of the smallest mode
above half the product of the two smaller dimensions. -/
theorem divisible_interval (hn : ∀ i, 2 ≤ v i) (hr : 2 ≤ r)
    (hg : GenericComplexIdentifiable v r) (T : Three (univ : Finset (Fin 3)))
    (ha : 3≤v T.x) (hx : v T.x≤v T.y) (hy : v T.y≤v T.z)
    {m : ℕ} (hm : r ≤ m)
    (hd : m*(v T.x+v T.y+v T.z-2) ≤ v T.x*v T.y*v T.z)
    (hv : v T.x ∣ m) (hp : v T.x*v T.y < 2*m) :
    InfiniteMean v r ∧ FiniteAngularMean v r := by
  rcases le_or_gt r (v T.z) with h|h
  · exact one_large_dichotomy le_rfl hn hr hg T.z h
  exact of_network hn hr hg T hy hm (Terminal.uniform_strip ha hx hy (h.trans_le hm) hd hv hp)

end RankCompetition.TR05.Jet
