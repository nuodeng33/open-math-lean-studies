module

public import RA18.WeightEquiv
public import RA18.SparseModel
import Mathlib.Tactic.Linarith

/-! Reduction of unrestricted real GTZ to positive-weight systems of
at most r(r+1)/2 rows with independent rank-one outer products. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight
open Matrix Finset
variable {ι : Type} [Fintype ι] {r : ℕ}

def Sparse (r : ℕ) : Prop :=
  ∀ {κ : Type} [Fintype κ], r < Fintype.card κ → Fintype.card κ ≤ r * (r+1) / 2 →
    ∀ (A : Matrix κ (Fin r) ℝ) (w : κ → ℝ), Function.Injective A.mulVec →
      LinearIndependent ℝ (moment A) → (∀ i, 0 < w i) → ∑ i, w i ≤ 1 → Selects A w

theorem selects_square (hc : r = Fintype.card ι) (A : Matrix ι (Fin r) ℝ)
    (w : ι → ℝ) (hw : ∀ i, 0 < w i) (ht : ∑ i, w i ≤ 1) : Selects A w := by
  refine ⟨univ,card_univ.trans hc.symm,fun x => sum_le_sum fun i _ => ?_⟩
  have hp := (single_le_sum (f := w) (fun j _ => (hw j).le) (mem_univ i)).trans ht
  exact mul_le_of_le_one_left (sq_nonneg _) hp

theorem lift_selection {A : Matrix ι (Fin r) ℝ} {S : Finset ι} {v w : ι → ℝ}
    (he : (∑ i ∈ S, v i • moment A i) = ∑ i, w i • moment A i)
    (hs : Selects (cut A S) (fun i => v i.val)) : Selects A w := by
  classical
  obtain ⟨J,hj,hw⟩ := hs
  have hi : Function.Injective (Subtype.val : S → ι) := Subtype.val_injective
  refine ⟨J.image Subtype.val,(card_image_of_injective _ hi).trans hj,fun x => ?_⟩
  rw [sum_image hi.injOn,← moment_transfer he]
  exact hw x

theorem weighted_of_sparse (h : Sparse r) : Weighted r := by
  intro κ _ A w ha hw ht
  obtain ⟨S,v,_,hp,hs,he,hl⟩ := independent_support (moment A) univ w (fun i _ => hw i)
  have hi := cut_injective ha hw he
  have hlin : LinearIndependent ℝ (moment (cut A S)) := hl
  obtain ⟨hle,hbound⟩ := support_card hi hlin
  have hv : ∑ i : S, v i.val ≤ 1 := by
    change ∑ i ∈ S.attach, v i.val ≤ 1
    rw [sum_attach]
    exact hs.trans ht
  have hv' : ∀ i : S, 0 < v i.val := fun i => hp _ i.property
  apply lift_selection he
  rcases hle.eq_or_lt with heq|hlt
  · exact selects_square heq _ _ hv' hv
  exact h hlt hbound _ _ hi hlin hv' hv

theorem weighted_iff_sparse : Weighted r ↔ Sparse r := by
  refine ⟨?_,weighted_of_sparse⟩
  intro h κ _ _ _ A w ha _ hw ht
  exact h A w ha hw ht

theorem original_iff_sparse : Original ↔ ∀ r : ℕ, 1 ≤ r → Sparse r := by
  rw [original_iff_weighted]
  exact forall_congr' fun _ => forall_congr' fun _ => weighted_iff_sparse

end RA18.Weight
