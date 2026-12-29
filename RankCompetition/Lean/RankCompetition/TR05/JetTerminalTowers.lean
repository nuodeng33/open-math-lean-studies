module

public import RankCompetition.TR05.JetTerminalPairs

/-!
Reading two observations of a varying row in the same limiting space.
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
variable (W : ℝ → Bands I A B) (s j : I)

abbrev place (j : I) := LinearMap.single ℝ (fun _ : I => Grid A B) j

def shown : Space A B := (special W).comap (place j)

/-- The source rows only vary at orders two and three. -/
def quiet : Space A B where
  carrier := {v | ∃ x y : I → Grid A B, ∀ t : ℝ, place j v + t^2 • x + t^3 • y ∈ W t}
  zero_mem' := ⟨0,0,fun t => by simp⟩
  add_mem' := by
    rintro u v ⟨x,y,h⟩ ⟨x',y',g⟩
    refine ⟨x+x',y+y',fun t => ?_⟩
    rw [map_add,smul_add,smul_add,add_add_add_comm (place j u),add_add_add_comm]
    exact (W t).add_mem (h t) (g t)
  smul_mem' := by
    rintro c v ⟨x,y,h⟩
    refine ⟨c • x,c • y,fun t => ?_⟩
    rw [map_smul,smul_comm _ c,smul_comm (t^3) c,← smul_add,← smul_add]
    exact (W t).smul_mem c (h t)

/-- Coupled motion, retained at two consecutive orders. -/
def tow : Submodule ℝ (Grid A B × Grid A B) where
  carrier := {v | ∀ t : ℝ, t ≠ 0 → place s v.1 + t • place j v.2 ∈ W t}
  zero_mem' := fun t _ => by simp
  add_mem' := by
    intro u v h g t ht
    simp only [Prod.fst_add,Prod.snd_add,map_add,smul_add]
    rw [add_add_add_comm]
    exact (W t).add_mem (h t ht) (g t ht)
  smul_mem' := by
    intro c v h t ht
    simp only [Prod.smul_fst,Prod.smul_snd,map_smul]
    rw [smul_comm t c,← smul_add]
    exact (W t).smul_mem c (h t ht)

theorem quiet_shown : quiet W j ≤ shown W j := by
  rintro v ⟨x,y,h⟩
  have e : IsPoly (fun t : ℝ => t) := IsPoly.linear LinearMap.id
  exact ⟨_,((PMap.const (place j v)).add (PMap.smul (e.pow 2) (PMap.const x))).add
    (PMap.smul (e.pow 3) (PMap.const y)),by simp,fun t _ => h t⟩

theorem leading {v : Grid A B × Grid A B} (h : v ∈ tow W s j) : v.1 ∈ shown W s := by
  have e : IsPoly (fun t : ℝ => t) := IsPoly.linear LinearMap.id
  exact ⟨_,(PMap.const (place s v.1)).add (PMap.smul e (PMap.const (place j v.2))),
    by simp,h⟩

theorem trailing {v : Grid A B × Grid A B} (h : v ∈ tow W s j) (h₀ : v.1 ∈ quiet W s) :
    v.2 ∈ shown W j := by
  obtain ⟨x,y,hx⟩ := h₀
  have e : IsPoly (fun t : ℝ => t) := IsPoly.linear LinearMap.id
  refine ⟨fun t => place j v.2 - t • x - t^2 • y,
    ((PMap.const _).sub (PMap.smul e (PMap.const _))).sub
      (PMap.smul (e.pow 2) (PMap.const _)),by simp,fun t ht => ?_⟩
  apply ((W t).smul_mem_iff ht).mp
  have h₁ := (W t).sub_mem (h t ht) (hx t)
  rw [sub_add_eq_sub_sub,add_sub_add_left_eq_sub] at h₁
  rw [smul_sub,smul_sub,← mul_smul,← mul_smul,← pow_two,← pow_succ']
  exact h₁

end Terminal

end RankCompetition.TR05.Jet
