import KSFullLocalOptimalCharacter

namespace KSSiteRanks
open CategoryTheory KSJet KSLocalOptimal KSResidue KSLocalSize
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V planeMap)
open KSAnchorChart (degree)
open KSOuter (Vertex vertex)
open KSOuter.Atlas (levelSet)
open KSConductor (mapped)
open KSCrossGrid (left right)
open KSCocycleRows (positive negative)
open scoped KSSite KSProbe
variable {p : V} {K : Object p}

def cost (u : ℤ → ℕ) : ℕ := u (-2)+u (-1)+u 0+u 1+u 2

theorem common (s : Vertex) : cost (profile (degree s))=16 := by fin_cases s <;> decide

def least (s : Vertex) (K : Object p) :=
  optimal K (degree s) ∧
  (∃ L : Object p, Nonempty (HomotopyEquiv K L) ∧ L.IsKProjective ∧
    ∃ c : ℤ → ℕ, cost c=16 ∧ ∀ i, admits L i (c i)) ∧
  ∀ L : Object p, L.IsKProjective → dominates L K →
    ∀ c : ℤ → ℕ, (∀ i, admits L i (c i)) → 16 ≤ cost c

theorem exactSize (s : Vertex) (h : KSActiveChart.Chart K (degree s)) : least s K := by
  have t := fromChart h
  obtain ⟨L,u,_,_,q,g⟩ := t.1
  refine ⟨t,⟨L,u,q,_,common s,fun i => enough (g i)⟩,?_⟩
  intro W a r c w
  have e i := t.2 W a r i _ (w i)
  rw [←common s]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (e _) (e _)) (e _)) (e _)) (e _)

end
end KSSiteRanks