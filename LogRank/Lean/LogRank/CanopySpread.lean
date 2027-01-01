module

public import LogRank.CanopyRare
public import LogRank.CanopyWash

/-! One near maximizer controls every contraction at every scale on both sides of the same table. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Canopy

open Finset Real
open scoped Classical
open Matrix Moment Compression
variable {H J X Y Z : Type} [Fintype H] [Fintype J] [Fintype Z]
    {U V : Finset X} {T W : Finset Y} {K : ℕ} {c R δ L : ℝ}


open LogRankConjecture
variable {f : X → Y → Bool} {x : X → H → ℝ} {y : Y → H → ℝ}

def Dispersed (L c : ℝ) (U : Finset X) (x : X → H → ℝ) : Prop :=
  ∀ {δ : ℝ}, 0 < δ → δ ≤ 1/4 →
  ∀ {J : Type} [Fintype J] (A : Matrix J H ℝ), Contractive A →
    4*c^2*Angle.mass A ≤ δ^2 →
      ((U.filter fun i => 4*δ < test A (x i)).card:ℝ) ≤
        (U.card:ℝ) * exp (2 - L*(δ/16))

theorem Stable.spread (h : Stable f L c U T) (hf : Fit f U T c x y)
    (hl : 0 ≤ L) : Dispersed L c U x := by
  intro δ hp hd J _ A hA hm
  let V := U.filter fun i => 4*δ < test A (x i)
  have hs : V ⊆ U := filter_subset _ _
  by_cases hv : V.Nonempty
  · obtain ⟨D,hD,hn,hsize,a,b,ha,hb,hv'⟩ := CanopyWash.wash_half hv
      (fun i hi => hf.left i (hs hi)) hf.right hf.pos hp hd
      (fun _ hi _ hj => (hf.abs (hs hi) hj).le) hA hm (fun _ hi => (mem_filter.mp hi).2)
    refine h.rare hf hl hp hd (u := a) (v := b) ⟨hn,hf.col,mul_pos (gain_pos hp hd) hf.pos,ha,hb,?_⟩ hsize
    intro i hi j hj
    rw [hv',hf.value i (hs (hD hi)) j hj,factor,mul_assoc _ c]
  · change (V.card:ℝ) ≤ _
    rw [not_nonempty_iff_eq_empty.mp hv,card_empty,Nat.cast_zero]
    positivity

theorem Stable.surface (h : Stable f L c U T) (hf : Fit f U T c x y)
    (hl : 0 ≤ L) (hp : 0 < δ) (hd : δ ≤ 1/4) :
    ((U.filter fun i => en (x i) ≤ 1-δ).card:ℝ) ≤ (U.card:ℝ) * exp (2 - L*(δ/16)) := by
  let V := U.filter fun i => en (x i) ≤ 1 - δ
  by_cases hv : V.Nonempty
  · refine h.rare hf hl hp hd (u := fun i => (1+δ/2) • x i)
      (v := fun j => (1-δ/4) • y j)
      ⟨hv,hf.col,mul_pos (gain_pos hp hd) hf.pos,?_,?_,?_⟩ (by change V.card ≤ 2 * V.card; omega)
    · exact fun _ hi => CanopyWash.fst_unit hp (mem_filter.mp hi).2
    · intro j hj
      rw [Square.en_factor]
      have hh : (1-δ/4)^2 ≤ 1 := by nlinarith
      exact (mul_le_of_le_one_right (sq_nonneg _) (hf.right _ hj)).trans hh
    intro i hi j hj
    rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,hf.value i (mem_filter.mp hi).1 j hj,
      factor]
    ring
  · change (V.card:ℝ) ≤ _
    rw [not_nonempty_iff_eq_empty.mp hv,card_empty,Nat.cast_zero]
    positivity

end LogRank.Canopy
