module

public import LogRank.CanopyWashEnergy
public import LogRank.SampleLevel

/-! Discard at most half the population by testing the whitened vectors directly. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.CanopyWash

open Finset Real Matrix Compression Moment
open scoped Classical
variable {H J X Y : Type} [Fintype H] [Fintype J]
    {U V : Finset X} {T : Finset Y} {x : X → H → ℝ} {y : Y → H → ℝ}
    {A : Matrix J H ℝ} {P B : Matrix H H ℝ} {c δ t : ℝ}

theorem half_mass (hu : U.Nonempty) (hd : 0 < δ)
    {f : X → ℝ} (hn : ∀ i ∈ U, 0 ≤ f i) (hm : avg U f ≤ δ/2) :
    ∃ V ⊆ U, V.Nonempty ∧ U.card ≤ 2*V.card ∧ ∀ i ∈ V, f i ≤ δ := by
  let V := U.filter fun i => f i ≤ δ
  let W := U.filter fun i => ¬ f i ≤ δ
  have hsum : V.card + W.card = U.card := card_filter_add_card_filter_not _
  have he : δ * avg U (fun i => if ¬ f i ≤ δ then (1:ℝ) else 0) ≤ δ/2 := by
    rw [← avg_mul]
    apply le_trans _ hm
    apply avg_mono
    intro i hi
    split
    · rename_i h
      simpa only [mul_one] using (not_le.mp h).le
    simpa only [mul_zero] using hn i hi
  rw [avg_flag,← mul_div_assoc,div_le_iff₀ (card_real hu)] at he
  have hW : (2:ℝ) * (W.card:ℝ) ≤ U.card := by
    apply le_of_mul_le_mul_left _ hd
    change δ * (W.card:ℝ) ≤ _ at he
    linarith only [he]
  have hn' : 2*W.card ≤ U.card := by exact_mod_cast hW
  have hn₀ := hu.card_pos
  exact ⟨V,filter_subset _ _,card_pos.mp (by omega),by omega,fun _ hi => (mem_filter.mp hi).2⟩

theorem Whitening.drop (h : Whitening U x t P B) (ht : 0 < t)
    (hA : Contractive A) {v : H → ℝ} (hv : en v ≤ 1)
    (hg : 4*δ < test A v) (hl : test A (P *ᵥ v) ≤ δ) :
    en (P *ᵥ v) ≤ 1-δ := by
  have hsum := en_add (A *ᵥ (v-P *ᵥ v)) (A *ᵥ P *ᵥ v)
  rw [← mulVec_add,sub_add_cancel] at hsum
  have hr : en (A *ᵥ (v - P *ᵥ v)) ≤ en v - en (P *ᵥ v) :=
    (hA _).trans (h.loss ht v)
  change 4*δ < en (A *ᵥ v) at hg
  change en (A *ᵥ P *ᵥ v) ≤ δ at hl
  linarith only [hsum,hr,hg,hl,hv]

theorem Whitening.select (h : Whitening U x t P B) (ht : 0 < t)
    (hu : U.Nonempty) (hx : ∀ i ∈ U, en (x i) ≤ 1)
    (hδ : 0 < δ) (hA : Contractive A) (hm : Angle.mass A ≤ t*(δ/2))
    (hg : ∀ i ∈ U, 4*δ < test A (x i)) :
    ∃ V ⊆ U, V.Nonempty ∧ U.card ≤ 2*V.card ∧ ∀ i ∈ V, en (P *ᵥ x i) ≤ 1-δ := by
  have hcost := le_of_mul_le_mul_left ((h.output A).trans hm) ht
  obtain ⟨V,hs,hn,hv,hh⟩ :=
    half_mass hu hδ (fun i _ => en_nn (A *ᵥ P *ᵥ x i)) hcost
  exact ⟨V,hs,hn,hv,fun i hi => h.drop ht hA (hx i (hs hi)) (hg i (hs hi)) (hh i hi)⟩

end LogRank.CanopyWash
