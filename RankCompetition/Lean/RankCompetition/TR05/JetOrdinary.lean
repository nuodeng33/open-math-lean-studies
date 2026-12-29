module

public import RankCompetition.TR05.JetCenter
public import RankCompetition.TR05.GrowthNormalized

/-!
Two ways to supply the lower-dimensional tangent hypothesis, by restriction and by the general growth bound.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block RankCompetition.TR05.Confluence

theorem Ordinary.down {K Q : Type} {H : Chart K Q} {u v : ℕ}
    (h : Ordinary H v) (hl : u ≤ v) : Ordinary H u := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hl
  obtain ⟨x,hx⟩ := h
  refine ⟨fun i => x (Fin.castAdd l i),?_⟩
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro w hw
  have hs : Growth.assemble (tangent H) x (Fin.append w (fun _ : Fin l => 0)) = 0 := by
    rw [Growth.assemble_apply,Fin.sum_univ_add]
    simp only [Fin.append_left,Fin.append_right,map_zero,sum_const_zero,add_zero]
    exact hw
  have he := hx (hs.trans (map_zero _).symm)
  funext i
  simpa using congrFun he (Fin.castAdd l i)

variable {d m : ℕ} {n : Fin d → ℕ} (p : Full n) (S : Finset (Fin d))

theorem ordinary_small
    (h : ∀ j < m + ∑ i ∈ S, (n i - 1), j * ((∑ i ∈ S, (n i - 1)) + 1) <
      ∏ i ∈ S, n i) :
    Ordinary (chart p S) m := by
  obtain ⟨x,hx,hi,_⟩ := Growth.ample p (S:=S) (k:=m) ⊥ (m + Fintype.card (Coord p S))
    (by rw [card_coord,card_cell];exact h) le_rfl (by simp)
  refine ⟨fun i => Growth.point p (x i),?_⟩
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro u hu
  let w (i : Fin m) := Growth.motion p (x i) (u i).1 (u i).2
  have he : Growth.assemble (Growth.reduced p) x w = 0 := by
    rw [Growth.assemble_apply]
    simp only [w,Growth.motion_apply p (hx _)]
    exact hu
  have hw : w = 0 := hi (he.trans (map_zero _).symm)
  funext i
  obtain ⟨h₁,h₂⟩ := Growth.motion_kernel p (hx i) _ _ (congrFun hw i)
  exact Prod.ext h₁ h₂

end RankCompetition.TR05.Jet
