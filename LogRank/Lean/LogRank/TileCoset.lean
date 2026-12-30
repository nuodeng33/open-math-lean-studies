module

public import LogRank.TileCaptureCore
public import LogRank.TileSchedule
public import LogRank.SpreadSupport

/-! Coset masses from finite restrictions, counting repeated labels with their full multiplicities. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Tile

open Finset Real
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n j k m : ℕ} {X Y G : Type} {L P : Submodule ℤ E} {x : X → E}

open Spread

def rowLaw {S : Finset X} (o : ↥S) : Law ↥S :=
  uniformOn univ ⟨o,mem_univ _⟩

variable [AddCommGroup G] [Fintype G] {S : Finset X}

theorem event_size (o : ↥S) (u : ↥S → G) (U : AddSubgroup G) (a : G)
    {c : ℝ} (hc : exp (-c) ≤ ∑ v, if v-a ∈ U then (law (rowLaw o) u).val v else 0) :
    ∃ T : Finset X, T ⊆ S ∧ T.Nonempty ∧ log S.card - log T.card ≤ c ∧
      ∀ i : ↥S, i.val ∈ T → u i - a ∈ U := by
  let C := univ.filter (fun i : ↥S => u i - a ∈ U)
  have hp := E_law (rowLaw o) u (fun v => if v-a ∈ U then 1 else 0)
  simp only [E,mul_ite,mul_one,mul_zero] at hp
  rw [hp] at hc
  simp only [rowLaw,uniformOn,mem_univ,ite_true,card_univ,Fintype.card_coe,
    ← sum_filter, sum_const,nsmul_eq_mul, ← div_eq_mul_inv] at hc
  change exp (-c) ≤ (C.card:ℝ)/S.card at hc
  let T := C.image Subtype.val
  have hk : T.card = C.card := card_image_of_injective _ Subtype.val_injective
  have hs : 0 < (S.card:ℝ) := by exact_mod_cast card_pos.mpr (show S.Nonempty from ⟨o,o.property⟩)
  rw [le_div_iff₀ hs,← hk] at hc
  have ht : 0 < (T.card:ℝ) := (mul_pos (exp_pos _) hs).trans_le hc
  refine ⟨T,?_,card_pos.mp (by exact_mod_cast ht),?_,?_⟩
  · intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact i.property
  · have h := log_le_log (by positivity) hc
    rw [log_mul (exp_pos _).ne' hs.ne', log_exp] at h
    linarith
  · intro i hi
    obtain ⟨j,hj,he⟩ := mem_image.mp hi
    rw [← (show j = i from Subtype.ext he)]
    exact (mem_filter.mp hj).2

end LogRank.Tile
