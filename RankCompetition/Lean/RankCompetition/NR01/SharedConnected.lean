module

public import RankCompetition.NR01.SharedDomain

/-!
On any connected set of effective data the active side is constant at each slot. This holds for the stable core even if its components are larger than the robust components.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open StructureCompetition StructureCompetition.SemiGeometry StructureCompetition.RealProjection Set Topology
open scoped Classical

namespace RankCompetition.NR01.Shared

variable {n j r : ℕ}

variable {S : Set (source n j r)}

def portion (p : source n j r) (b : Bool) : Data n j :=
  if b then p.val.1 else p.val.2

theorem selects (hs : IsConnected S) (l : Slot n j) :
    ∃ b, ∀ p ∈ S, emit n j r p l = portion p b l := by
  let U := {p : source n j r | p.val.1 l ≠ 0}
  let V := {p : source n j r | p.val.2 l ≠ 0}
  have hu : IsOpen U := isOpen_ne_fun
    ((continuous_apply l).comp continuous_subtypeVal.fst) continuous_const
  have hv : IsOpen V := isOpen_ne_fun
    ((continuous_apply l).comp continuous_subtypeVal.snd) continuous_const
  have hh (p : source n j r) : p ∈ U ∨ p ∈ V :=
    (p.property.2.2 l).imp And.left And.right
  by_cases h : (S ∩ U).Nonempty
  · refine ⟨true,fun p hp => ?_⟩
    have hn : p.val.2 l = 0 := by
      by_contra h'
      obtain ⟨a,_,ha,hb⟩ := hs.isPreconnected U V hu hv (fun p _ => hh p) h ⟨p,hp,h'⟩
      rcases a.property.2.2 l with h₁|h₁
      · exact hb h₁.2
      exact ha h₁.1
    change p.val.1 l + p.val.2 l = p.val.1 l
    rw [hn,add_zero]
  refine ⟨false,fun p hp => ?_⟩
  have hn : p.val.1 l = 0 := by
    by_contra hn
    exact h ⟨p,hp,hn⟩
  change p.val.1 l + p.val.2 l = p.val.2 l
  rw [hn,zero_add]

theorem one_side (p : source n j r) (b : Bool) (u : Fin n → Slot n j)
    (h : ∀ i, emit n j r p (u i) = portion p b (u i)) :
    Factors (fun i k => emit n j r p (u k) i) r := by
  have he : uses (portion p b) r := by
    cases b
    · exact p.property.2.1
    exact p.property.1
  obtain ⟨a,w,ha,hw,hq⟩ := he
  exact ⟨a,fun k i => w k (u i),ha,fun _ _ => hw _ _,fun i k => (congrFun (h k) i).trans (hq i (u k))⟩

end RankCompetition.NR01.Shared
