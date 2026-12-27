module

public import RankCompetition.NR01.GaleDistinct

/-!
Choose the whole family under one change of basis. A single vertex cannot be assigned two different polygon labels.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Gale.Flag

open RankCompetition.NR01.Odd Odd.Slice Filter Topology

variable {V W : Submodule ℝ E} {x y u v c b z : E}

variable {n : ℕ} [NeZero n] (p : Pair n 9)

/-- Exact representatives can be selected on distinct incident vertices. -/
def Marks (V W : Submodule ℝ E) (u v b c : E) :=
  ∃ f : Fin n ↪ Points (tangent V u) b, ∀ j, Labeled p j (support (f j).val) ∧
    ∃ y : Points (tangent W v) c, Disjoint (support (f j).val) (support y.val)

variable {A B : ℕ → E ≃ₗ[ℝ] E}

theorem eventual_marks (hn : 3 ≤ n) (hp : Perp p.space ≤ p.flip.space)
    (hA : ∀ z, Tendsto (fun m => A m z) atTop (𝓝 z)) :
    ∀ᶠ m in atTop, Dual (A m) (B m) →
      General (p.space.map (A m).toLinearMap) →
      ∀ v b c : E, Anchor (p.space.map (A m).toLinearMap) (B m p.flip.base) b →
        Anchor (p.flip.space.map (B m).toLinearMap) v c →
        Marks p (p.space.map (A m).toLinearMap) (p.flip.space.map (B m).toLinearMap)
          (B m p.flip.base) v b c := by
  choose t ht hs using eventual_mark (B:=B) p hn hp hA
  filter_upwards [eventually_all.mpr hs,separated (B:=B) p hn hA t ht]
    with m hem hsep hd hg v b c hb hc
  choose f hf he hf' using fun j => hem j hd hg v b c hb hc
  have inj : Function.Injective f := by
    intro j k e
    obtain ⟨hV,hp',hu⟩ := (hb.feasible _).mp (f j).property.1
    exact hsep hd j k _ hV hp' hu (hf j) (by rw [e];exact hf k)
  exact ⟨⟨f,inj⟩, fun j => ⟨he j,hf' j⟩⟩

omit [NeZero n] in
theorem Marks.count (h : Marks p V W u v b c) : n ≤
    (univ.filter (fun x : Points (tangent V u) b =>
      ∃ y : Points (tangent W v) c, Disjoint (support x.val) (support y.val))).card := by
  obtain ⟨f,hf⟩ := h
  have hx : (univ.image f).card = n :=
    (card_image_of_injective _ f.injective).trans (by simp)
  refine hx.ge.trans (card_le_card ?_)
  intro x he
  obtain ⟨i,_,rfl⟩ := mem_image.mp he
  exact mem_filter.mpr ⟨mem_univ _,(hf i).2⟩

end RankCompetition.NR01.Gale.Flag
