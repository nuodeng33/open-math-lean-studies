module

public import RankCompetition.TR05.FanCollapse

/-!
Perturb a valid sparse specialization inside the same polynomial
system and then move to the original affine tensor chart. The selected
rows can be strictly fewer than the available rows.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Fan

open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
open RankCompetition.TR05.Confluence
variable {I J K Q L R M A B : Type}

variable [Fintype I] {C : Chart K Q} {H : Labels I} {e : K}

theorem Possible.enlarge (h : Possible C H e univ L) [Nonempty L] (f : L ↪ R) :
    Possible C H e univ R := by
  obtain ⟨x,g,_,ht⟩ := h
  let F : R → L := Function.invFun f
  have hf (l : L) : F (f l) = l := Function.leftInverse_invFun f.injective l
  refine ⟨x,g ∘ F,by simp [Localized],test_iff.mpr ?_⟩
  intro z u he ho hr
  obtain ⟨hz,_⟩ := test_iff.mp ht z (u ∘ f) he ho
    (fun j => by simpa only [Function.comp_apply,hf] using hr (f j))
  refine ⟨hz,?_⟩
  subst z
  funext j
  have hu : row C H x 0 (g (F j)) (u j) = 0 := hr j
  have hx : (fun _ : L => u j) = 0 :=
    (test_iff.mp ht 0 (fun _ => u j) rfl (by simp)
      (fun i => by simpa [row] using hu)).2
  exact congrFun hx (F j)

variable [Fintype K] [Fintype Q] [Fintype M]

theorem generic_base (H : Labels I) (e : K) :
    General (fun z : Data (Option M) I K => z.1 H.a e ≠ 0 ∧ ∀ i, z.2 none i ≠ 0) := by
  have h₁ : General (fun z : Data (Option M) I K => z.1 H.a e ≠ 0) := by
    refine ⟨fun z => z.1 H.a e,?_,⟨1,one_ne_zero⟩,fun _ h => h⟩
    exact .linear (show Data (Option M) I K →ₗ[ℝ] ℝ from
      {toFun := fun z => z.1 H.a e, map_add' := by intros; rfl, map_smul' := by intros; rfl})
  have h₂ (i : I) : General (fun z : Data (Option M) I K => z.2 none i ≠ 0) := by
    refine ⟨fun z => z.2 none i,?_,⟨1,one_ne_zero⟩,fun _ h => h⟩
    exact .linear (show Data (Option M) I K →ₗ[ℝ] ℝ from
      {toFun := fun z => z.2 none i, map_add' := by intros; rfl, map_smul' := by intros; rfl})
  exact h₁.and ((General.all univ (P:=fun i (z : Data (Option M) I K) =>
      z.2 none i ≠ 0) (fun i _ => h₂ i)).mono (fun _ h i => h i (mem_univ _)))

theorem Possible.detect (E : Chart M R) (h : Possible C H e univ L) [Fintype L]
    [Nonempty L] (hc : Complete H) (hl : Fintype.card L ≤ Fintype.card M+1) :
    ∃ (x : X I K) (y : X I M), Detect C E H x y := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card L ≤ Fintype.card (Option M) by simpa using hl)
  obtain ⟨_,_,_,ht⟩ := h.enlarge f
  obtain ⟨z,hz,ha,hg⟩ := (ht.whole.and (generic_base H e)).some
  exact ⟨z.1,columns H z.2,hz.detect E hc ha hg⟩

end RankCompetition.TR05.Fan
