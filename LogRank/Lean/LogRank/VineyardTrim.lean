module

public import LogRank.VineyardShared

/-! A bounded row set shared by all later targets and centers. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Vineyard

open Finset Real
open scoped Classical
open Matrix Compression LogRankConjecture
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    {D n k : ℕ} {r δ θ : ℝ} {z : X → I → ℝ}



variable {S : Finset X} {B : Fin D → X → J → ℝ}

theorem Shared.trim [Nonempty X] {H L : Matrix X J ℝ}
    (h : Shared z S H L) (hs : (Fintype.card X:ℝ) ≤ 2*S.card) :
    ∃ T ⊆ S, (S.card:ℝ) ≤ 2*T.card ∧ ∀ x ∈ T, en (L x) ≤ 8 := by
  have hp : 0 < (Fintype.card X:ℝ) := by positivity
  have hh : S.Nonempty := card_pos.mp (by exact_mod_cast (show 0 < (S.card:ℝ) by linarith))
  let _ := hh.to_subtype
  have hm : ∑ i : ↥S, en (L i.val) ≤ 2*(Fintype.card X:ℝ) := by
    change ∑ i ∈ S.attach, en (L i.val) ≤ _
    rw [sum_attach S (fun i => en (L i))]
    have hL := h.mass
    rw [Angle.mass_sum] at hL
    simp only [en_sum]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ S)
      (fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _)).trans hL
  obtain ⟨T,ht,hT⟩ := Volume.half (fun i : ↥S => en_nn (L i.val)) (by positivity) hm
  rw [Fintype.card_coe] at ht hT
  refine ⟨T.image Subtype.val,image_subset_iff.mpr (fun i _ => i.property),?_,?_⟩
  · rw [card_image_of_injective _ Subtype.val_injective]
    exact_mod_cast ht
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  exact (hT i hi).trans ((div_le_iff₀ (by exact_mod_cast card_pos.mpr hh :
    (0:ℝ) < S.card)).mpr (by linarith only [hs]))

theorem Prepared.share [Nonempty X] (h : Prepared z D r θ S)
    (hb : ∀ n x, en (B n x) ≤ 1) :
    ∃ (L : Matrix X (Joint I J D) ℝ) (T : Finset X),
      Shared z S (tensor D θ z B) L ∧ T ⊆ S ∧
        (Fintype.card X:ℝ) ≤ 4*T.card ∧ ∀ x ∈ T, en (L x) ≤ 8 := by
  obtain ⟨L,hl⟩ := h.toCloud.share S hb
  obtain ⟨T,ht,hp,hw⟩ := hl.trim h.half
  exact ⟨L,T,hl,ht,by linarith only [hp,h.half],hw⟩

theorem Shared.same {H L : Matrix X J ℝ}
    (h : Shared z S H L) {f : X → ℝ} (hf : AffineOn z S f)
    (c : ℝ) (a : I → ℝ) (u : J → ℝ)
    (hu : ∀ x ∈ S, f x = c + z x ⬝ᵥ a + (H *ᵥ u) x) :
    ∃ v : J → ℝ, (∀ x ∈ S, f x = c + z x ⬝ᵥ a + (L *ᵥ v) x) ∧ en v ≤ en u := by
  obtain ⟨b,d,hb⟩ := hf
  have ht : AffineOn z S (H *ᵥ u) := by
    refine ⟨b-a,d-c,fun x hx => ?_⟩
    rw [dotProduct_sub]
    linarith only [hu x hx,hb x hx]
  obtain ⟨v,hv,he⟩ := h.lift u ht
  exact ⟨v,fun x hx => by rw [hv x hx,hu x hx],he⟩

end LogRank.Vineyard
