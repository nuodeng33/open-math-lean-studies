module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Real.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Squared lookup probes for O6

Pairs of signed lookup probes give an explicit right inverse for their output
readout map. A single positive probe per input pair is also sufficient.
The output weights enter linearly, so these are surjectivity checks for the
output derivative at any parameter containing the indicated probe slots.
-/

open scoped BigOperators

namespace MAIS.O6SquareProbes

noncomputable section

variable {A B C : Type*} [DecidableEq A] [DecidableEq B]

def oneHot {I : Type*} [DecidableEq I] (i a : I) : ℝ :=
  if i = a then 1 else 0

/-- One squared hidden response, with an explicit sign on the second lookup. -/
def probe (η sign : ℝ) (i : A) (j : B) (a : A) (b : B) : ℝ :=
  (η * oneHot i a + sign * η * oneHot j b) ^ 2

private theorem probe_sub (η : ℝ) (i a : A) (j b : B) :
    probe η 1 i j a b - probe η (-1) i j a b =
      (4 * η ^ 2) * (oneHot i a * oneHot j b) := by
  unfold probe
  ring

variable [Fintype A] [Fintype B]

/-- Output readout of two probe slots for each pair of input indices. -/
def readout (η : ℝ) (V : (A → B → C → ℝ) × (A → B → C → ℝ))
    (a : A) (b : B) (c : C) : ℝ :=
  ∑ i, ∑ j, (V.1 i j c * probe η 1 i j a b + V.2 i j c * probe η (-1) i j a b)

theorem readout_opposite_apply (η : ℝ) (w : A → B → C → ℝ) (a : A) (b : B) (c : C) :
    readout η (w, fun i j k => -w i j k) a b c = (4 * η ^ 2) * w a b c := by
  unfold readout
  calc
    _ = ∑ i, ∑ j, w i j c * ((4 * η ^ 2) * (oneHot i a * oneHot j b)) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      change w i j c * probe η 1 i j a b + -w i j c * probe η (-1) i j a b = _
      rw [← probe_sub η i a j b]
      ring
    _ = ∑ i, ∑ j, if i = a then if j = b then (4 * η ^ 2) * w i j c else 0 else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      by_cases hi : i = a <;> by_cases hj : j = b <;> simp [oneHot, hi, hj, mul_comm]
    _ = _ := by simp

/-- Arbitrary output tensors can be synthesized by changing only the probe output columns. -/
theorem readout_surjective {η : ℝ} (hη : η ≠ 0) :
    Function.Surjective (readout (A := A) (B := B) (C := C) η) := by
  intro Y
  let w : A → B → C → ℝ := fun i j c => Y i j c / (4 * η ^ 2)
  refine ⟨(w, fun i j c => -w i j c), ?_⟩
  funext a b c
  rw [readout_opposite_apply]
  exact mul_div_cancel₀ (Y a b c) (mul_ne_zero (by norm_num) (pow_ne_zero 2 hη))

/-- Readout using one positive probe at each input pair. -/
def positiveReadout (η : ℝ) (V : A → B → C → ℝ) (a : A) (b : B) (c : C) : ℝ :=
  ∑ i, ∑ j, V i j c * probe η 1 i j a b

theorem positiveReadout_apply (η : ℝ) (V : A → B → C → ℝ) (a : A) (b : B) (c : C) :
    positiveReadout η V a b c = η ^ 2 *
      (2 * V a b c + (∑ j, V a j c) + ∑ i, V i b c) := by
  have hswap : (∑ i, ∑ j, if i = a then V i j c else 0) = ∑ j, V a j c := by
    rw [Finset.sum_comm]
    simp
  have hpoint : (∑ i, ∑ j, if i = a then if j = b then 2 * V i j c else 0 else 0)
      = 2 * V a b c := by
    calc
      _ = ∑ i, if i = a then 2 * V i b c else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : i = a <;> simp [hi]
      _ = _ := by simp
  calc
    positiveReadout η V a b c = η ^ 2 * (∑ i, ∑ j, (
        (if i = a then V i j c else 0) + (if j = b then V i j c else 0) +
        (if i = a then if j = b then 2 * V i j c else 0 else 0))) := by
      unfold positiveReadout
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hi : i = a <;> by_cases hj : j = b <;> simp [probe, oneHot, hi, hj] <;> ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, hswap, hpoint, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      ring

private def positiveCore : (A → B → ℝ) →ₗ[ℝ] (A → B → ℝ) where
  toFun X a b := 2 * X a b + (∑ j, X a j) + ∑ i, X i b
  map_add' X Y := by
    funext a b
    simp only [Pi.add_apply, Finset.sum_add_distrib]
    ring
  map_smul' t X := by
    funext a b
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum]
    ring

omit [DecidableEq A] [DecidableEq B] in
private theorem positiveCore_surjective :
    Function.Surjective (positiveCore (A := A) (B := B)) := by
  apply LinearMap.injective_iff_surjective.mp
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro X hX
  let row a := ∑ j, X a j
  let col b := ∑ i, X i b
  let total := ∑ a, row a
  have htotal : (∑ b, col b) = total := Finset.sum_comm
  have hzero (a : A) (b : B) : 2 * X a b + row a + col b = 0 :=
    congrFun (congrFun hX a) b
  have hrows (a : A) : (2 + Fintype.card B : ℝ) * row a + total = 0 := by
    have h := congrArg (fun f : B → ℝ => ∑ b, f b) (funext (hzero a))
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_zero] at h
    change 2 * row a + (Fintype.card B : ℝ) * row a + (∑ b, col b) = 0 at h
    rw [htotal] at h
    linarith
  have htotalZero : total = 0 := by
    have h := congrArg (fun f : A → ℝ => ∑ a, f a) (funext hrows)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_zero] at h
    change (2 + Fintype.card B : ℝ) * total + (Fintype.card A : ℝ) * total = 0 at h
    have hz : (2 + Fintype.card B + Fintype.card A : ℝ) * total = 0 := by linarith
    have hpos : 0 < (2 + Fintype.card B + Fintype.card A : ℝ) := by positivity
    exact (mul_eq_zero.mp hz).resolve_left hpos.ne'
  have hr (a : A) : row a = 0 := by
    have hpos : 0 < (2 + Fintype.card B : ℝ) := by positivity
    exact (mul_eq_zero.mp (by simpa [htotalZero] using hrows a)).resolve_left hpos.ne'
  have hc (b : B) : col b = 0 := by
    have h := congrArg (fun f : A → ℝ => ∑ a, f a) (funext fun a => hzero a b)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_zero, hr] at h
    change 2 * col b + 0 + (Fintype.card A : ℝ) * col b = 0 at h
    have hz : (2 + Fintype.card A : ℝ) * col b = 0 := by linarith
    have hpos : 0 < (2 + Fintype.card A : ℝ) := by positivity
    exact (mul_eq_zero.mp hz).resolve_left hpos.ne'
  funext a b
  change X a b = 0
  linarith [hzero a b, hr a, hc b]

/-- The output columns of one positive probe per input pair span every output table. -/
theorem positiveReadout_surjective {η : ℝ} (hη : η ≠ 0) :
    Function.Surjective (positiveReadout (A := A) (B := B) (C := C) η) := by
  classical
  intro Y
  choose X hX using fun c => positiveCore_surjective (fun a b => Y a b c / η ^ 2)
  refine ⟨fun a b c => X c a b, ?_⟩
  funext a b c
  rw [positiveReadout_apply]
  change η ^ 2 * positiveCore (X c) a b = Y a b c
  rw [hX]
  exact mul_div_cancel₀ _ (pow_ne_zero 2 hη)

end

theorem exists_zero_column_preserving_readout {I X Y : Type*} [Fintype I]
    (hidden : I → X → ℝ) (V : I → Y → ℝ) (t : I → ℝ) (i : I) (hti : t i ≠ 0)
    (hrel : ∀ x, ∑ j, t j * hidden j x = 0) :
    ∃ W : I → Y → ℝ, (∀ y, W i y = 0) ∧
      ∀ x y, (∑ j, W j y * hidden j x) = ∑ j, V j y * hidden j x := by
  refine ⟨fun j y => V j y - (V i y / t i) * t j, ?_, ?_⟩
  · intro y
    change V i y - (V i y / t i) * t i = 0
    rw [div_mul_cancel₀ _ hti, sub_self]
  · intro x y
    simp only [sub_mul, mul_assoc, Finset.sum_sub_distrib]
    rw [← Finset.mul_sum, hrel x, mul_zero, sub_zero]

#print axioms readout_surjective
#print axioms positiveReadout_surjective
#print axioms exists_zero_column_preserving_readout

end MAIS.O6SquareProbes
