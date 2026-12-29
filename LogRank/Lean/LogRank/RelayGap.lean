module

public import LogRank.RelayDensity
public import LogRank.SliceGap

/-! Transpose a large copy, retain both cover lower bounds, and pass to perturbed menus. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Relay

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

open Spread BlockLift StructureCompetition

theorem copied {D : Board (64*m)} (hm : 16 ≤ m) {N : A → B → Bool}
    (ho : Copies (Slice.original D) N)
    {a : Bool} (hc : Covers N a d) : 2^(m*m) ≤ 16*d := by
  obtain ⟨U,V,hu,hv,l,r,p,he⟩ := ho
  have h : Slice.Occurs (Slice.original D) (Function.swap N) :=
    ⟨U,V,by omega,by omega,r,l,fun _ => p,he⟩
  obtain ⟨L,R,hr⟩ := hc
  exact Slice.inherited D rfl hm h (b := a)
    ⟨R,L,fun y x => (hr x y).trans (exists_congr fun _ => and_comm)⟩

theorem severe [Fintype A] [Fintype B] {N : A → B → Bool}
    (hh : ∀ (a : Bool) (d : ℕ), Covers N a d → 2^(m*m) ≤ 16*d) :
    Slice.Severe m N := by
  refine ⟨hh,?_,?_⟩
  · apply (pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp
    rw [pow_add]
    exact hh false _ ((computes_min _).covers false)
  intro a d hd he
  have hn : ¬ Covers N a d := fun ha => he.not_ge (hh _ _ ha)
  exact ⟨hn,(no_cover_iff_gap _ _ hd).mp hn,rect_adaptive _ _,fun h => h.gap hd hn⟩

end LogRank.Relay
