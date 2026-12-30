module

public import LogRank.PrismTree

/-! Follow an expensive branch down the tree, retaining a single affine subspace in the original coordinates. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Prism

open Finset Real
open scoped Classical
open LogRank.Spread LogRank.Fork LogRankConjecture
variable {G : Type} [Fintype G] [AddCommGroup G]
variable {n k r m t : ℕ} {a b : ℝ}

theorem kernel_comp (A B : Cube n →ₗ[ZMod 2] Cube n) :
    Fintype.card (LinearMap.ker (A.comp B)) ≤
      Fintype.card (LinearMap.ker A) * Fintype.card (LinearMap.ker B) := by
  let X := ↥(LinearMap.ker (A.comp B))
  let Y := ↥(LinearMap.ker A)
  let u : X → Y := fun x => ⟨B x.val,x.property⟩
  have hex (y : Y) : ∃ z : Cube n, ∀ x : X, u x = y → B z = B x.val := by
    by_cases h : ∃ x : X, u x = y
    · obtain ⟨x,hx⟩ := h
      exact ⟨x.val,fun x' hx' => congrArg Subtype.val (hx.trans hx'.symm)⟩
    exact ⟨0,fun x hx => (h ⟨x,hx⟩).elim⟩
  choose z hz using hex
  let j : X → Y × ↥(LinearMap.ker B) := fun x =>
    (u x,⟨x.val-z (u x),by rw [LinearMap.mem_ker,map_sub,hz (u x) x rfl,sub_self]⟩)
  have hi : Function.Injective j := by
    intro x y he
    have ha : u x = u y := congrArg Prod.fst he
    have hb : x.val - z (u x) = y.val - z (u y) := congrArg (fun t => t.2.val) he
    rw [ha] at hb
    exact Subtype.ext (sub_left_injective hb)
  rw [← Fintype.card_prod]
  exact Fintype.card_le_of_injective _ hi

def branch (f : Cube n → Bool) (s : Cube n) (A : Cube n →ₗ[ZMod 2] Cube n) :=
  fun x => f (s + A x)

theorem Tree.cost {f : Cube n → Bool} (h : Tree n k f m) :
    ∃ (s : Cube n) (A : Cube n →ₗ[ZMod 2] Cube n),
      Fintype.card (LinearMap.ker A) ≤ 2^m ∧
      Expands (spec (branch f s A)) k ∧
      detCommComplexity (table f) ≤ detCommComplexity (table (branch f s A)) + 2*m := by
  induction h with
  | @done f b h =>
    have he : branch f 0 LinearMap.id = f := by funext x; simp [branch]
    refine ⟨0,LinearMap.id,?_,by rwa [he],?_⟩
    · simpa using (one_le_pow₀ (by decide : (1:ℕ) ≤ 2) (n := b))
    rw [he]
    exact Nat.le_add_right _ _
  | @split f b m A ha _ ih =>
    obtain ⟨s,ht⟩ := worst_shift f A
    obtain ⟨t,B,hB,hx,hf⟩ := ih s
    have he : branch f (s+A t) (A.comp B) = branch (fun x => f (s+A x)) t B := by
      funext x
      simp only [branch,LinearMap.comp_apply,map_add,add_assoc]
    refine ⟨s+A t,A.comp B,(kernel_comp A B).trans ?_,by rwa [he],?_⟩
    · apply (Nat.mul_le_mul (lt_two_height _).le hB).trans
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) ha
    rw [he]
    change detCommComplexity (table f) ≤ detCommComplexity (table (fun x => f (s+A x))) +
      2 * height (Fintype.card (LinearMap.ker A)) at ht
    omega

end LogRank.Prism
