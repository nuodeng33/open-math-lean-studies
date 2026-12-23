module

public import StructureCompetition.IsolatedGaps.Loose

/-! Counting all eight free prefix parameters in the genuine program subfamilies. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module
open scoped Polynomial
noncomputable section

abbrev HeadSpace := Fin 8 → ℝ
def fromHead (x : HeadSpace) : Prefix := ⟨x 0,x 1,x 2,x 3,x 4,x 5,x 6,x 7⟩

theorem arbitrary_prefix (P : Prefix) : ∃ x : HeadSpace, fromHead x = P :=
  ⟨![P.d,P.e,P.h6,P.h5,P.h4,P.h3,P.h2,P.h1],rfl⟩

def prefixField (x : HeadSpace) := Finset.univ.image x

lemma prefix_size (x : HeadSpace) : (prefixField x).card ≤ 8 :=
  Finset.card_image_le.trans (by simp)

lemma prefix_known (x : HeadSpace) : Specified (prefixField x) (fromHead x) := by
  let s := prefixField x
  have hx (i : Fin 8) : x i ∈ scalars s :=
    scalar_recorded (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have t := known_X_pow s
  exact ⟨(t 8).add (((((((t 6).scale (hx 2)).add ((t 5).scale (hx 3))).add
     ((t 4).scale (hx 4))).add ((t 3).scale (hx 5))).add
     ((t 2).scale (hx 6))).add ((known_X s).scale (hx 7))),
    (t 4).add (((t 2).scale (hx 0)).add ((known_X s).scale (hx 1)))⟩

def actual (l : Level) (P : Prefix) := augment (old P l) (realProduct P l)

theorem actual_funded (l : Level) (P : Prefix) : Funded (actual l P) (pivots l) 8 := by
  obtain ⟨x,rfl⟩ := arbitrary_prefix P
  have hp := prefix_known x
  have hy : Known (prefixField x) (realProduct (fromHead x) l) := by
    rw [product_eq]
    exact (known_pow hp.1 _).mul (known_pow hp.2 _)
  obtain ⟨e,he,hr⟩ := track_last hp l hy (product_block _ _).degree
  exact ⟨e,prefixField x,he,hr,prefix_size x⟩

lemma actual_bound (l : Level) (P : Prefix) : bounded (actual l P) l.degree :=
  bounded_augment (bounded_mono (old_bounded _ _) (by have := cap_gap l;omega))
    (product_block P l).degree.le

def FreeRead (l : Level) (n : ℕ) (p : ℝ[X]) := ∃ P, Output (actual l P) n p

theorem free_cost (l : Level) (n : ℕ) {p : ℝ[X]} (h : FreeRead l n p) :
    ∃ s : Finset ℝ, Known s p ∧ s.card ≤ 8 + fees n (l.budget+2) := by
  obtain ⟨P,hp⟩ := h
  simpa only [pivots_card] using loose_extension n (actual_funded l P) hp

theorem free_dependence (l m : Level)
    {p : ℝ[X]} (hp : FreeRead l (m.budget-l.budget) p) (a b : ℝ) :
    ¬AlgebraicIndependent ℚ (fun i : Fin (m.degree+1) => (p.comp (affine a b)).coeff i.val) := by
  obtain ⟨s,hs,he⟩ := free_cost _ _ hp
  have hu : 8 + fees (m.budget-l.budget) (l.budget+2) + 2 < m.degree+1 := by
    cases l <;> cases m <;> decide
  exact affine_dependence hs (by omega) a b

end

end StructureCompetition.IsolatedGaps
