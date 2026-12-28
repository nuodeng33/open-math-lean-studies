module

public import LogRank.SpreadDivide

/-! An extension of the column set from arbitrary independent labels. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Spread

open Finset Real
open scoped Classical
variable {A B C D I G : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype I] [Fintype G]

open Matrix Module LogRankConjecture ProductGrowth
variable {X Y : Type} [Fintype X] [Fintype Y]

variable (p : X → A) (u : X → B → ZMod 2)

/-- Adjoin all independent flips of the row classes to each base column. -/
def inflate (t : B × Word A) (x : X) : ZMod 2 := u x t.1 + t.2 (p x)

def envelope := univ.image (inflate p u)

theorem include_env {t : B} {v : Word A} :
    inflate p u (t,v) ∈ envelope p u := mem_image_of_mem _ (mem_univ _)

omit [Fintype G] in
theorem sums_witness [AddCommGroup G] {s : Finset G} {z : G} (hz : z ∈ sums s s) :
    ∃ x ∈ s, ∃ y ∈ s, z = x+y := by
  obtain ⟨⟨x,y⟩,h,rfl⟩ := mem_image.mp hz
  exact ⟨x,(mem_product.mp h).1,y,(mem_product.mp h).2,rfl⟩

theorem envelope_sum :
    (sums (envelope p u) (envelope p u)).card ≤ Fintype.card B * (envelope p u).card := by
  let g (a : B × Word X) : Word X := fun x => u x a.1 + a.2 x
  have he : sums (envelope p u) (envelope p u) ⊆
      (univ ×ˢ envelope p u).image g := by
    intro z hz
    obtain ⟨b,hb,c,hc,rfl⟩ := sums_witness hz
    obtain ⟨⟨i,v⟩,_,h₁⟩ := mem_image.mp hb
    obtain ⟨⟨j,w⟩,_,h₂⟩ := mem_image.mp hc
    change inflate p u (i,v) = b at h₁
    change inflate p u (j,w) = c at h₂
    subst b c
    refine mem_image.mpr ⟨(i,inflate p u (j,v+w)),mem_product.mpr ⟨mem_univ _,include_env p u⟩,?_⟩
    funext x
    simp only [g,inflate,Pi.add_apply]
    abel
  exact (card_le_card he).trans (card_image_le.trans (by rw [card_product,card_univ]))

def pieceSign (ij : A × B) (x : X) : ℝ :=
  if p x = ij.1 then sgn (u x ij.2) else 0

theorem envelope_width : width (envelope p u) ≤ Fintype.card A * Fintype.card B := by
  have hl : space (envelope p u) ≤ Submodule.span ℝ (Set.range (pieceSign p u)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨⟨j,h⟩,_,rfl⟩ := mem_image.mp hz
    have he : (fun x => sgn (inflate p u (j,h) x)) =
        ∑ i, sgn (h i) • pieceSign p u (i,j) := by
      funext x
      simp [inflate,pieceSign,Finset.sum_apply,sgn_add,mul_comm]
    rw [he]
    refine Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ ?_)
    exact Submodule.subset_span (Set.mem_range_self _)
  exact (Submodule.finrank_mono hl).trans ((finrank_range_le_card _).trans_eq
    (Fintype.card_prod _ _))

end LogRank.Spread
