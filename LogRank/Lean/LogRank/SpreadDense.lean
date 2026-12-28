module

public import LogRank.SpreadFinite

/-! The mass cost and density cost of one translate have a bounded product. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Spread

open Finset Real
open scoped Classical
variable {A B C D I G : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype I] [Fintype G]


variable [AddCommGroup G] {s : Finset G} {K : ℕ}

/-- We use a joint cost for the fraction retained in the set and the
fraction filled in the coset. -/
theorem density (ht : Binary G) (hs : s.Nonempty) (hk : 0 < K)
    (hd : (sums s s).card ≤ K * s.card) :
    ∃ C L : Finset G, C.Nonempty ∧ C ⊆ s ∧ C ⊆ L ∧ Flat L ∧
      L.card * s.card ≤ K^514 * C.card * C.card := by
  obtain ⟨C,L,hc,hu,hl,hf,he⟩ := coset ht (uniformOn s hs)
  rw [uniform_support] at hu
  refine ⟨C,L,hc,hu,hl,hf,?_⟩
  have hh : ∑ x ∈ C, (uniformOn s hs).val x = (C.card:ℝ) * (s.card:ℝ)⁻¹ := by
    have ha : ∑ x ∈ C, (uniformOn s hs).val x = ∑ _x ∈ C, (s.card:ℝ)⁻¹ :=
      sum_congr rfl fun _ hx => uniform_mem hs (hu hx)
    rw [ha,sum_const,nsmul_eq_mul]
  rw [hh] at he
  have hm : (L.card:ℝ) ≤ (K:ℝ)^514 * (C.card * (s.card:ℝ)⁻¹) * C.card :=
    he.trans (by gcongr; exact uniform_bill hs hk hd)
  have hp := card_pos.mpr hs
  have he' : (L.card:ℝ) * s.card ≤ (K:ℝ)^514 * C.card * C.card := by
    apply (mul_le_mul_of_nonneg_right hm (by positivity : (0:ℝ) ≤ s.card)).trans_eq
    field_simp
  exact_mod_cast he'

omit [Fintype G] in
theorem sum_count {C : Finset G} (hc : C ⊆ s) (hd : (sums s s).card ≤ K * s.card)
    {W : Finset G} (hw : W ⊆ s)
    (hi : ∀ a ∈ W, ∀ b ∈ W, ∀ x ∈ C, ∀ y ∈ C, a+x = b+y → a = b) :
    W.card * C.card ≤ K * s.card := by
  let g (z : G × G) := z.1+z.2
  have he : Set.InjOn g (↑(W ×ˢ C)) := by
    rintro ⟨a,x⟩ ha ⟨b,y⟩ hb h
    obtain ⟨h₁,h₂⟩ := mem_product.mp ha
    obtain ⟨h₃,h₄⟩ := mem_product.mp hb
    have hab := hi a h₁ b h₃ x h₂ y h₄ h
    change a+x = b+y at h
    rw [hab] at h ⊢
    rw [add_left_cancel h]
  rw [← card_product,← card_image_of_injOn he]
  apply le_trans _ hd
  exact card_le_card (image_mono g (product_subset_product hw hc))

end LogRank.Spread
