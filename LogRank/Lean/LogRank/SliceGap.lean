module

public import LogRank.SliceAll
public import LogRank.BlockSwitch

/-! Both colors retain the quadratic lower bound and the observation gap after the same deletion and the same column flip. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Slice

open Finset Matrix Module Switchboard Axis Fibre LogRankConjecture
open scoped Classical
variable {X Y Z A B I J : Type} {s q u a b c d h k m n r p : ℕ}


open BlockLift StructureCompetition

def original (D : Board n) := twist D (fun _ => false) (fun _ => false)

structure Severe [Fintype A] [Fintype B] (m : ℕ) (N : A → B → Bool) : Prop where
  covers : ∀ (b : Bool) (d : ℕ), Covers N b d → 2^(m*m) ≤ 16*d
  depth : m*m ≤ 4+detCommComplexity N
  menus : ∀ (b : Bool) (d : ℕ), 0 < d → 16*d < 2^(m*m) → SwitchGap N b d

theorem inherited (D : Board n) (hn : n = 64*m) (hm : 16 ≤ m)
    {N : A → B → Bool} (ho : Occurs (original D) N)
    {b : Bool} (hc : Covers N b d) : 2^(m*m) ≤ 16*d := by
  obtain ⟨U,V,hu,hv,l,r,c,he⟩ := ho
  have hs : Fintype.card (TwistInput n) = Fintype.card (Square n)*2 := by
    simp [TwistInput]
  have hd : (3*2+1)*Fintype.card (Square n) ≤ 2*(U.card+V.card) := by omega
  have ht : (fun x y => N (l x) (r y)) =
      fun x y => twist D (fun _ => false) c x.val y.val := by
    funext x y
    simp [he,original,twist]
  have hv' := hc.pullInputs l r
  rw [ht] at hv'
  exact (expensive_density D hn hm _ _ _ _ _ hd hv').trans_eq (by ring)

theorem severe [Fintype A] [Fintype B] (D : Board n) (hn : n = 64*m) (hm : 16 ≤ m)
    {N : A → B → Bool} (ho : Occurs (original D) N) : Severe m N := by
  have hh := fun (b : Bool) (d : ℕ) => inherited D hn hm ho (b := b) (d := d)
  refine ⟨hh,?_,?_⟩
  · apply (pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp
    rw [pow_add]
    exact hh false _ ((computes_min _).covers false)
  intro b d hd he
  have hn' : ¬ Covers N b d := fun hb => he.not_ge (hh _ _ hb)
  exact ⟨hn',(no_cover_iff_gap _ _ hd).mp hn',rect_adaptive _ _,fun h => h.gap hd hn'⟩

end LogRank.Slice
