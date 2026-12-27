module

public import PolygonXC.ShareDictionary
public import Mathlib.Algebra.BigOperators.Fin

/-! Reflection of a nonnegative quadratic test on an integer interval. Compare the two-facet reflection step of Bogomolov et al., arXiv 1401.8138, Lemma 1. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace FixedXC

namespace Spatial.Grid
open PolygonXC PolygonXC.Share

variable {N k : ℕ} {J : Type}

def Quad (f : Fin N → ℝ) := ∃ a b c : ℝ, ∀ i, f i = a + b * i.val + c * (i.val:ℝ)^2

def half (N : ℕ) := (N+1)/2

def reflect (i : Fin N) : Fin N := ⟨N-1-i.val,by omega⟩

def small (i : Fin N) : Fin (half N) :=
  ⟨min i.val (reflect i).val,by unfold half reflect; simp only; omega⟩

def low : Fin (half N) → Fin N := Fin.castLE (by unfold half; omega)

def folded (f : Fin N → ℝ) (i : Fin (half N)) := min (f (low i)) (f (reflect (low i)))

lemma reflect_real (i : Fin N) : ((reflect i).val : ℝ) = ((N-1 : ℕ):ℝ) - i.val := by
  simp only [reflect,Nat.cast_sub (show i.val ≤ N-1 by omega)]

lemma gap (i : Fin (half N)) : ((low i).val:ℝ) ≤ (reflect (low i)).val := by
  have hi := i.isLt
  unfold half at hi
  exact_mod_cast (show (low i).val ≤ (reflect (low i)).val by simp [low,reflect]; omega)

theorem fold_data {f : Fin N → ℝ} (hf : Quad f) :
    Quad (folded f) ∧ ∃ b : ℝ, ∀ i : Fin N,
      f i = folded f (small i) +
        (max ((i.val:ℝ)-(reflect i).val) 0 * max b 0 +
         max (((reflect i).val:ℝ)-i.val) 0 * max (-b) 0) := by
  obtain ⟨a,b,c,hf⟩ := hf
  let h : ℝ := (↑(N-1 : ℕ) : ℝ)
  let B := b + c*h
  have diff (i : Fin N) : f i - f (reflect i) = ((i.val:ℝ)-(reflect i).val)*B := by
    rw [hf,hf,reflect_real]
    unfold B h
    ring
  have he (i : Fin N) : folded f (small i) = min (f i) (f (reflect i)) := by
    rcases le_total i.val (reflect i).val with hi|hi
    · have h₀ : low (small i) = i := Fin.ext (min_eq_left hi)
      rw [folded,h₀]
    have h₀ : low (small i) = reflect i := Fin.ext (min_eq_right hi)
    have h₁ : reflect (reflect i) = i := by ext; simp [reflect]; omega
    rw [folded,h₀,h₁,min_comm]
  constructor
  · rcases le_total 0 B with hp|hp
    · refine ⟨a,b,c,fun i => ?_⟩
      have hle := sub_nonpos.mp ((diff (low i)).trans_le
        (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (gap i)) hp))
      rw [folded,min_eq_left hle,hf]
      rfl
    refine ⟨a+b*h+c*h^2,-b-2*c*h,c,fun i => ?_⟩
    have hle := sub_nonneg.mp ((mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.mpr (gap i)) hp).trans_eq (diff (low i)).symm)
    rw [folded,min_eq_right hle,hf,reflect_real]
    simp only [low,Fin.val_castLE,h]
    ring
  refine ⟨B,fun i => ?_⟩
  rw [he]
  generalize hx : (i.val:ℝ) = x
  generalize hy : ((reflect i).val:ℝ) = y
  have eq := diff i
  rw [hx,hy] at eq
  rcases le_total x y with h|h
  · rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h),zero_mul,zero_add]
    rcases le_total 0 B with hb|hb
    · rw [max_eq_right (neg_nonpos.mpr hb),mul_zero,add_zero,min_eq_left
        (sub_nonpos.mp (eq.trans_le (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hb)))]
    · rw [max_eq_left (neg_nonneg.mpr hb),min_eq_right (sub_nonneg.mp
        ((mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) hb).trans_eq eq.symm))]
      linarith only [eq]
  · rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h),zero_mul,add_zero]
    rcases le_total 0 B with hb|hb
    · rw [max_eq_left hb,min_eq_right (sub_nonneg.mp
        ((mul_nonneg (sub_nonneg.mpr h) hb).trans_eq eq.symm))]
      linarith only [eq]
    · rw [max_eq_right hb,mul_zero,add_zero,min_eq_left
        (sub_nonpos.mp (eq.trans_le (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h) hb)))]

end Spatial.Grid

end FixedXC
