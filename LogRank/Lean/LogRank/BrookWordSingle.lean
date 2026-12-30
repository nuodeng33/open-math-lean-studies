module

public import LogRank.BrookWordGrading

/-! One alphabet, with the physical unshuffle product dual to the sum over masks. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Matrix Moment Jet
open scoped Classical

theorem length_nil_iff {Z : Type} {d : ℕ} (w : Key Z d) :
    w.val.length = 0 ↔ w = empty Z d := by
  rw [List.length_eq_zero_iff]
  exact ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩

def table₁ (Z : Type) [Fintype Z] (d : ℕ) : ShuffleTable (Key Z d) where
  mat := (cut Z d)ᵀ
  nil := empty Z d
  deg w := w.val.length
  deg_zero := length_nil_iff
  degree := cut_length
  unit := by
    intro i w
    rw [transpose_apply,cut_left]
    split_ifs <;> rfl
  comm := cut_swap
  assoc := cut_coassoc

abbrev R₁ (Z : Type) [Fintype Z] (d : ℕ) := ShuffleRing (table₁ Z d)

def coeff₁ (Z : Type) [Fintype Z] (d : ℕ) : R₁ Z d ≃ₗ[ℝ] (Key Z d → ℝ) :=
  ShuffleRing.coeff (table₁ Z d)

def constant₁ (Z : Type) [Fintype Z] (d : ℕ) : R₁ Z d →ₐ[ℝ] ℝ :=
  ShuffleRing.constant (table₁ Z d)

def positive₁ (Z : Type) [Fintype Z] (d : ℕ) : Ideal (R₁ Z d) :=
  RingHom.ker (constant₁ Z d).toRingHom

variable {Z : Type} [Fintype Z] {d : ℕ}

@[simp] theorem coeff₁_mul (a b : R₁ Z d) :
    coeff₁ Z d (a*b) = mix (coeff₁ Z d a) (coeff₁ Z d b) := rfl

@[simp] theorem coeff₁_one (Z : Type) [Fintype Z] (d : ℕ) :
    coeff₁ Z d 1 = Jet.one Z d := by
  funext i
  change (1 : R₁ Z d).entries i = Jet.one Z d i
  rw [ShuffleRing.entries_one,Jet.one]
  dsimp only [table₁]
  split_ifs <;> grind

@[simp] theorem constant₁_apply (a : R₁ Z d) :
    constant₁ Z d a = coeff₁ Z d a (empty Z d) := rfl

@[simp] theorem mem_positive₁ {a : R₁ Z d} :
    a ∈ positive₁ Z d ↔ coeff₁ Z d a (empty Z d) = 0 := Iff.rfl

theorem coeff₁_mul_zero {s t : ℕ} {a b : R₁ Z d}
    (ha : ∀ i : Key Z d, i.val.length < s → coeff₁ Z d a i = 0)
    (hb : ∀ i : Key Z d, i.val.length < t → coeff₁ Z d b i = 0)
    (w : Key Z d) (hw : w.val.length < s+t) : coeff₁ Z d (a*b) w = 0 :=
  ShuffleRing.Above.mul (s := s) (t := t) (a := a) (b := b) ha hb w hw

theorem coeff₁_pow_zero {s n : ℕ} {a : R₁ Z d}
    (ha : ∀ i : Key Z d, i.val.length < s → coeff₁ Z d a i = 0)
    (w : Key Z d) (hw : w.val.length < n*s) : coeff₁ Z d (a^n) w = 0 :=
  ShuffleRing.Above.pow (s := s) (a := a) ha n w hw

theorem coeff₁_positive_pow {n : ℕ} {a : R₁ Z d} (ha : a ∈ positive₁ Z d ^ n)
    (w : Key Z d) (hw : w.val.length < n) : coeff₁ Z d a w = 0 :=
  ShuffleRing.positive_pow_le (table₁ Z d) n ha w hw

theorem positive₁_pow (Z : Type) [Fintype Z] (d : ℕ) : positive₁ Z d ^ (d+1) = ⊥ :=
  ShuffleRing.positive_pow_bot (table₁ Z d) fun i => i.property

end LogRank.Square.Fast.Brook
