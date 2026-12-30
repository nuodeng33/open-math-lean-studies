module

public import LogRank.VineyardMask
public import LogRank.VolumeHalf

/-! A common dictionary inside the original affine space. All eligible readouts, including their separate linear parts, are preserved exactly. -/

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

def AffineOn (z : X → I → ℝ) (S : Finset X) (f : X → ℝ) :=
  ∃ (b : I → ℝ) (c : ℝ), ∀ x ∈ S, f x = c + z x ⬝ᵥ b

structure Shared (z : X → I → ℝ) (S : Finset X) (H L : Matrix X J ℝ) : Prop where
  rank : L.rank ≤ Fintype.card I + 1
  space : LinearMap.range L.mulVecLin ≤ LinearMap.range (restrict S (augmented z)).mulVecLin
  mass : Angle.mass L ≤ 2 * (Fintype.card X : ℝ)
  lift : ∀ u : J → ℝ, AffineOn z S (H *ᵥ u) →
    ∃ v : J → ℝ, (∀ x ∈ S, (L *ᵥ v) x = (H *ᵥ u) x) ∧ en v ≤ en u

theorem Cloud.share (h : Cloud z D r θ) (S : Finset X)
    (hb : ∀ n x, en (B n x) ≤ 1) :
    ∃ L, Shared z S (tensor D θ z B) L := by
  have hm : ((augmented z).rank:ℝ) ≤ r :=
    (Nat.cast_le.mpr (augmented_rank z)).trans (by simpa using h.size)
  obtain ⟨L,hr,hl,hc,he⟩ := h.refit S hb (0 : Matrix X Unit ℝ) (augmented z) hm
  have hz : restrict S (0 : Matrix X Unit ℝ) = 0 := by ext; simp [restrict]
  rw [hz] at hl
  have hz' : LinearMap.range (0 : Matrix X Unit ℝ).mulVecLin = ⊥ := by
    rw [LinearMap.range_eq_bot]
    ext v x
    simp
  rw [hz',sup_bot_eq] at hl
  refine ⟨L,hr.trans (augmented_rank z),hl,hc,?_⟩
  rintro u ⟨b,c,hf⟩
  have ha := aff_mem z b c
  rw [← range_mulVecLin] at ha
  obtain ⟨w,hw⟩ := ha
  have hw' (x : X) (hx : x ∈ S) :
      ((0 : Matrix X Unit ℝ) *ᵥ 0) x + (tensor D θ z B *ᵥ u) x = (augmented z *ᵥ w) x := by
    rw [zero_mulVec,Pi.zero_apply,zero_add,hf x hx]
    exact (congrFun hw x).symm
  obtain ⟨a,v,hv,hu⟩ := he w 0 u hw'
  refine ⟨v,fun x hx => ?_,?_⟩
  · simpa using (hv x hx).trans (hw' x hx).symm
  exact (le_add_of_nonneg_left (en_nn a)).trans (hu.trans_eq (by simp [en]))

end LogRank.Vineyard
