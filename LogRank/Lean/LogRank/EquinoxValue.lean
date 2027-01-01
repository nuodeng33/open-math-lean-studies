module

public import LogRank.EquinoxEqual
public import LogRank.TwistExpansion
public import LogRank.TunedTrace

/-! The uniform nuclear norm divided by the square root of the area. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Equinox

open Finset Real
open scoped Classical
open Matrix Angle Compression LogRankConjecture Volume Subtable
variable {X Y H Z J : Type} {f : X → Y → Bool}
  {U V : Finset X} {T W : Finset Y} {L A B c : ℝ} {r n k : ℕ}


def norm (f : X → Y → Bool) (U : Finset X) (T : Finset Y) : ℝ :=
  nuclear (Paths.signed (cut f U T)) / areaRoot ↥U ↥T

theorem area_pos (hu : U.Nonempty) (ht : T.Nonempty) :
    0 < areaRoot ↥U ↥T := by
  rw [areaRoot,Fintype.card_coe,Fintype.card_coe]
  exact Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr (card_pos.mpr hu)) (Nat.cast_pos.mpr (card_pos.mpr ht)))

theorem area_le (g : X → Y → Bool) [Fintype X] [Fintype Y] :
    areaRoot X Y ≤ nuclear (Paths.signed g) := by
  have hh (i : X) (j : Y) : Paths.signed g i j ^ 2 = 1 := by
    cases h : g i j <;> norm_num [Paths.signed,h]
  have ha := mass_le_nuclear (Paths.signed g)
  simp only [mass_sum,hh,sum_const,card_univ,nsmul_eq_mul,mul_one] at ha
  exact Real.sqrt_le_iff.mpr ⟨nuclear_nn _,ha⟩

theorem norm_ge (f : X → Y → Bool) (hu : U.Nonempty) (ht : T.Nonempty) :
    1 ≤ norm f U T := (one_le_div (area_pos hu ht)).mpr (area_le _)

theorem norm_pos (f : X → Y → Bool) (hu : U.Nonempty) (ht : T.Nonempty) :
    0 < norm f U T := zero_lt_one.trans_le (norm_ge f hu ht)

theorem norm_bound [Fintype Y] (hf : (commMatrix f).rank ≤ r) (hu : U.Nonempty)
    (ht : T.Nonempty) : norm f U T ≤ √((r:ℝ)+1) := by
  rw [norm,div_le_iff₀ (area_pos hu ht),mul_comm]
  exact Tuned.trace ((rank_pullInputs f (Subtype.val : ↥U → X)
    (Subtype.val : ↥T → Y)).trans hf)

theorem swap_norm (f : X → Y → Bool) (U : Finset X) (T : Finset Y) :
    norm (fun j i => f i j) T U = norm f U T := by
  change nuclear (Paths.signed (cut f U T))ᵀ / areaRoot ↥T ↥U = _
  rw [Volume.trans,norm,areaRoot,mul_comm]
  rfl

end LogRank.Equinox
