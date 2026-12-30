module

public import LogRank.TileCapture

/-! A parity class permits division of all differences by two without leaving the lattice. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Tile

open Finset Real
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n j k m : ℕ} {X Y G : Type} {L P : Submodule ℤ E} {x : X → E}

variable {S T : Finset X}

theorem inject_scale {u : ℝ} (hu : 0 < u) (hf : Set.InjOn x (S : Set X)) :
    Set.InjOn (fun i => u • x i) (S : Set X) := by
  intro i hi j hj h
  exact hf hi hj (smul_right_injective E hu.ne' h)

private theorem select_class [Fintype G] (hs : S.Nonempty) (u : ↥S → G) :
    ∃ T : Finset X, T ⊆ S ∧ T.Nonempty ∧ S.card ≤ T.card * Fintype.card G ∧
      ∀ i j : ↥S, i.val ∈ T → j.val ∈ T → u i = u j := by
  let D (g : G) : Finset ↥S := univ.filter fun i => u i = g
  let _ : Nonempty ↥S := ⟨⟨hs.choose,hs.choose_spec⟩⟩
  obtain ⟨g,hg,h⟩ := (univ.image u).exists_max_image (fun v => (D v).card)
    (univ_nonempty.image _)
  let T := (D g).image Subtype.val
  have hv (i : ↥S) (hi : i.val ∈ T) : u i = g := by
    obtain ⟨j,hj,he⟩ := mem_image.mp hi
    rw [← (show j = i from Subtype.ext he)]
    exact (mem_filter.mp hj).2
  refine ⟨T,?_,?_,?_,fun i j hi hj => (hv i hi).trans (hv j hj).symm⟩
  · intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact j.property
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp hg
    exact ⟨i.val,mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,rfl⟩,rfl⟩⟩
  · rw [show T.card = (D g).card from card_image_of_injective _ Subtype.val_injective]
    have hk : (univ : Finset ↥S).card ≤ (D g).card * Fintype.card G :=
      (Finset.card_le_mul_card_image _ _ h).trans (Nat.mul_le_mul_left _ (card_le_univ _))
    simpa using hk

theorem parity_grid [FiniteDimensional ℝ E] (h : Weak (grid x S)) (hs : S.Nonempty) :
    ∃ T : Finset X, T ⊆ S ∧ T.Nonempty ∧
      log S.card - log T.card ≤ dim (grid x S) ∧
      grid (fun i => (1/2:ℝ) • x i) T ≤ grid x S := by
  obtain ⟨b,_⟩ := basis h
  obtain ⟨φ,_,hd⟩ := parityZMod b
  let o : ↥S := ⟨hs.choose,hs.choose_spec⟩
  obtain ⟨T,ht,hne,hc,hφ⟩ := select_class hs (fun i => φ (shift x S o i))
  refine ⟨T,ht,hne,?_,?_⟩
  · simp only [Fintype.card_fun,Fintype.card_fin,ZMod.card] at hc
    have ht₀ : 0 < (T.card:ℝ) := by exact_mod_cast card_pos.mpr hne
    have he := log_le_log (by exact_mod_cast card_pos.mpr hs : (0:ℝ) < S.card)
      (by exact_mod_cast hc : (S.card:ℝ) ≤ T.card * 2^dim (grid x S))
    rw [log_mul ht₀.ne' (by positivity),log_pow] at he
    have h₂ : Real.log 2 ≤ 1 := by
      linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [he,mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) (dim (grid x S)))]
  · apply grid_le
    intro i hi j hj
    let u : ↥S := ⟨i,ht hi⟩
    let v : ↥S := ⟨j,ht hj⟩
    obtain ⟨w,hw⟩ := hd (shift x S o u - shift x S o v)
      (by rw [map_sub]; exact sub_eq_zero.mpr (hφ u v hi hj))
    have he : (x i - x o.val) - (x j - x o.val) = (w:E) + w :=
      congrArg Subtype.val hw
    rw [sub_sub_sub_cancel_right,← two_smul ℝ] at he
    rw [← smul_sub,he,smul_smul,show (1/2:ℝ)*2=1 by norm_num,one_smul]
    exact w.property

end LogRank.Tile
