module

public import RankCompetition.TR05.JetRadial

/-!
Fill the unused directions with any finite list of independent radial blocks.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

open Polynomial RankCompetition.TR05.Group
variable {K Q I : Type} (H : Chart K Q) (b : I → ℕ)

def circles (S : Finset I) (p : I → K → ℝ[X]) :
    (Σ i : S, Fin (b i)) → Q → ℝ :=
  fun z => term (basePoly H.mask (p z.1)) z.2.val

def reserveSpace (A : Submodule ℝ (Q → ℝ)) (S : Finset I) (p : I → K → ℝ[X]) :=
  A ⊔ Submodule.span ℝ (Set.range (circles H b S p))

theorem circle_in (A : Submodule ℝ (Q → ℝ)) (S : Finset I)
    (p : I → K → ℝ[X]) {i : I} (hi : i ∈ S) {j : ℕ} (hj : j < b i) :
    term (basePoly H.mask (p i)) j ∈ reserveSpace H b A S p :=
  (show Submodule.span ℝ (Set.range (circles H b S p)) ≤ reserveSpace H b A S p
    from le_sup_right) (Submodule.subset_span ⟨⟨⟨i,hi⟩,⟨j,hj⟩⟩,rfl⟩)

theorem extend_list [Fintype Q] (A : Submodule ℝ (Q → ℝ)) (S : Finset I)
    (hd : finrank ℝ A + ∑ i ∈ S, b i ≤ Fintype.card Q) :
    ∃ p : I → K → ℝ[X], finrank ℝ A + ∑ i ∈ S, b i ≤ finrank ℝ (reserveSpace H b A S p) := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨0,by rw [sum_empty,add_zero];exact Submodule.finrank_mono le_sup_left⟩
  | @insert i S hi ih =>
    rw [sum_insert hi] at hd ⊢
    obtain ⟨p,hp⟩ := ih (by omega)
    let W := reserveSpace H b A S p
    have hw : finrank ℝ W ≤ finrank ℝ A + ∑ i ∈ S, b i := by
      apply (Submodule.finrank_add_le_finrank_add_finrank A _).trans
      refine Nat.add_le_add_left (le_trans (finrank_range_le_card _) ?_) _
      rw [Fintype.card_sigma]
      simp only [Fintype.card_fin]
      exact le_of_eq (sum_subtype S (fun _ => Iff.rfl) b).symm
    obtain ⟨f,hf⟩ := free_block H W.subtype_injective (b i) (by omega)
    let q := Function.update p i f
    let L := adjoin W.subtype (range (b i)) (term (basePoly H.mask f))
    let V := reserveSpace H b A (insert i S) q
    have h₀ : W ≤ V := by
      refine sup_le (show A ≤ V from le_sup_left) (Submodule.span_le.mpr ?_)
      rintro _ ⟨⟨u,j⟩,rfl⟩
      have hu := circle_in H b A (insert i S) q (mem_insert_of_mem u.property) j.isLt
      rw [show q u.val = p u.val from Function.update_of_ne
        (ne_of_mem_of_not_mem u.property hi) _ _] at hu
      exact hu
    have h₁ : L.range ≤ V := by
      rintro _ ⟨⟨v,c⟩,rfl⟩
      change v.val + ∑ j : ↥(range (b i)), c j • term (basePoly H.mask f) j.val ∈ V
      refine V.add_mem (h₀ v.property) (V.sum_mem ?_)
      intro k _
      refine V.smul_mem _ ?_
      have hu := circle_in H b A (insert i S) q (mem_insert_self i S)
        (mem_range.mp k.property)
      rw [show q i = f from Function.update_self ..] at hu
      exact hu
    have he : finrank ℝ L.range = finrank ℝ W + b i := by
      rw [LinearMap.finrank_range_of_inj (show Function.Injective L from hf),finrank_prod,
        finrank_pi,Fintype.card_coe,card_range]
    refine ⟨q,le_trans ?_ (Submodule.finrank_mono h₁)⟩
    rw [he];change finrank ℝ A + ∑ j ∈ S, b j ≤ finrank ℝ W at hp
    omega

end RankCompetition.TR05.Jet
