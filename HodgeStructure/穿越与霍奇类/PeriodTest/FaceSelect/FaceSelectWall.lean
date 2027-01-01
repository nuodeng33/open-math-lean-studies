import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith

/-! A discrete first collision. Positive multiples suffice, with no saturation. -/

namespace FaceSelect

variable {I D : Type*} [Fintype I] [AddCommMonoid D]

def tight (L : I → D →+ ℤ) (d : D) : Finset I :=
  Finset.univ.filter (fun i => L i d = 0)

@[simp] theorem mem_tight (L : I → D →+ ℤ) (d : D) (i : I) :
    i ∈ tight L d ↔ L i d = 0 := by simp [tight]

def Feasible (L : I → D →+ ℤ) (Z : Set I) (d : D) : Prop :=
  (∀ i, 0 ≤ L i d) ∧ ∀ i ∈ Z, L i d = 0

def Closed (M : Set D) : Prop :=
  ∀ ⦃d e : D⦄, d ∈ M → e ∈ M → d + e ∈ M

theorem Closed.multiple {M : Set D} (hm : Closed M) {d : D} (hd : d ∈ M)
    {n : ℕ} (hn : 0 < n) : n • d ∈ M := by
  induction n with
  | zero => exact (Nat.lt_irrefl _ hn).elim
  | succ n ih =>
    cases n with
    | zero => rw [succ_nsmul, zero_nsmul, zero_add]; exact hd
    | succ n => rw [succ_nsmul]; exact hm (ih (Nat.succ_pos _)) hd

theorem first_wall (x y : I → ℤ) (hx : ∀ i, 0 ≤ x i)
    (ht : ∀ i, x i = 0 → y i = 0) (hy : ∃ i, y i < 0) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧
      (∀ i, 0 ≤ (a : ℤ) * x i + (b : ℤ) * y i) ∧
      ∃ i, x i ≠ 0 ∧ (a : ℤ) * x i + (b : ℤ) * y i = 0 := by
  let B := Finset.univ.filter (fun i => y i < 0)
  have memB (i : I) : i ∈ B ↔ y i < 0 := by simp [B]
  have hB : B.Nonempty := by
    obtain ⟨i, hi⟩ := hy
    exact ⟨i, (memB i).mpr hi⟩
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image B
    (fun i => (x i : ℚ) / ((-y i : ℤ) : ℚ)) hB
  have hyj := (memB j).mp hj
  have hxj : x j ≠ 0 := fun he => hyj.ne (ht j he)
  have hpos : 0 < x j := lt_of_le_of_ne (hx j) (Ne.symm hxj)
  have hneg : 0 < -y j := neg_pos.mpr hyj
  refine ⟨(-y j).toNat, (x j).toNat, ?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · intro i
    rw [Int.toNat_of_nonneg hneg.le, Int.toNat_of_nonneg hpos.le]
    by_cases hi : y i < 0
    · have hni : 0 < -y i := neg_pos.mpr hi
      have hcr : x j * (-y i) ≤ x i * (-y j) := by
        have h := (div_le_div_iff₀ (Int.cast_pos.mpr hneg)
          (Int.cast_pos.mpr hni)).mp (hmin i ((memB i).mpr hi))
        exact_mod_cast h
      linarith only [hcr]
    · exact add_nonneg (mul_nonneg hneg.le (hx i)) (mul_nonneg hpos.le (le_of_not_gt hi))
  · refine ⟨j, hxj, ?_⟩
    rw [Int.toNat_of_nonneg hneg.le, Int.toNat_of_nonneg hpos.le]
    linarith only

end FaceSelect
