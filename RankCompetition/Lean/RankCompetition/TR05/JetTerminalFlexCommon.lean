module

public import RankCompetition.TR05.JetTerminalFlexView
public import RankCompetition.TR05.JetTerminalNetTogether

/-!
Impose the rank tests of all receivers at common coefficient tuples.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

namespace Terminal
open Circuit Polynomial RankCompetition.TR05.Group
variable {I A B : Type} {N u k L a b d r : ℕ}
namespace Net
variable [Fintype I] [Fintype A] [Fintype B] (D : Net I) (i : I)

theorem fixed_frame (z : I → Seed A B) : D.frame i z ≤ firm (D.frame i) z := by
  intro v hv
  apply hv
  constructor
  · apply (D.base i _).enlarge
    intro w hw
    obtain ⟨f,hf,he,hm⟩ := D.firm_test i _ hw
    exact ⟨fun t => f (clear i t),hf.comp (PMap.linear _),he,
      fun t => D.embedded i t (hm _)⟩
  · intro p hp v
    exact ⟨fun t => (0,outer (dx (t (D.f i)) p) v),
      PMap.prod (.const 0) (Layout.play (Sections.left _ _) (fun _ => .const _)),
      rfl, fun t => (D.basic i t).ownX _ hp v⟩
  · intro p hp v
    exact ⟨fun t => (0,outer v (dy (t (D.f i)) p)),
      PMap.prod (.const 0) (Layout.play (fun _ => .const _) (Sections.right _ _)),
      rfl, fun t => (D.basic i t).ownY _ hp v⟩
  · intro s hs p hp v
    exact ⟨fun t => (0,outer v (dy (t s) p)),
      PMap.prod (.const 0) (Layout.play (fun _ => .const _) (Sections.right _ _)),
      rfl, fun t => (D.basic i t).spread s hs _ hp v⟩
  · intro s p hp
    exact ⟨fun t => (0,line (t s) p), PMap.prod (.const 0) (Sections.radial _ _),
      rfl, fun t => (D.basic i t).radial s _ hp⟩

theorem simultaneously (c : I → ℕ)
    (h : ∀ j, ∃ z : I → Seed A B, c j ≤ finrank ℝ (D.frame j z)) :
    ∃ z : I → Seed A B, ∀ j, c j ≤ finrank ℝ (D.frame j z) := by
  choose x hx using h
  let e := Fintype.linearCombination ℝ x
  have hp (j) : e (Pi.single j 1) = x j := by
    simp [e,Fintype.linearCombination_apply,Pi.single_apply,ite_smul]
  have good (j : I) : General (fun t => c j ≤ finrank ℝ (D.frame j (e t))) := by
    have ht := firm_along (D.frame j) e (Pi.single j 1)
    rw [hp] at ht
    exact ht.mono fun _ he => (hx j).trans ((Submodule.finrank_mono (D.fixed_frame j _)).trans he)
  obtain ⟨t,ht⟩ := (General.all univ (P:=fun j t => c j ≤ finrank ℝ (D.frame j (e t)))
    (fun j _ => good j)).some
  exact ⟨e t,fun j => ht j (mem_univ j)⟩

end Net

end Terminal

end RankCompetition.TR05.Jet
