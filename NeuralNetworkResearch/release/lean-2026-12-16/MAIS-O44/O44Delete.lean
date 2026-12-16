import O44Long
import Mathlib.MeasureTheory.Integral.Average

/-! # O44 #64: common-domain reduction, deletion step

Use one shared freeze t for the whole sum of surviving rows, not one
minimizing bias per row. The first moment method supplies t after splitting
off the deleted input. It need not be chosen continuously or measurably. -/

open IntegralAscent.MAIS.O47 Matrix MeasureTheory Set

namespace O44

noncomputable section
variable {k m n : ℕ} {S : ℝ}

def eraseCol (S : ℝ) (p : Params n m) (i : Fin m) (t : ℝ) : Params n m :=
  ((fun r j => if j = i then 0 else p.1 r j),
   fun j => if j = i then (1-S)/2 else p.2 j + (p.1ᵀ * p.1) j i * t)

theorem gram_erase (S : ℝ) (p : Params n m) (i : Fin m) (t : ℝ) (j l : Fin m) :
    ((eraseCol S p i t).1ᵀ * (eraseCol S p i t).1) j l =
      if j = i ∨ l = i then 0 else (p.1ᵀ * p.1) j l := by
  by_cases h : j = i <;> by_cases h' : l = i <;>
    simp [eraseCol, Matrix.mul_apply, h, h']

theorem interference_erase (S : ℝ) (p : Params n m) (i : Fin m) (t : ℝ) :
    interference (eraseCol S p i t).1 ≤ interference p.1 := by
  rw [interference_eq_gram, interference_eq_gram]
  refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ => ?_
  rw [gram_erase]
  split_ifs <;> first | exact le_rfl | simp [sq_nonneg]

def part (i : Fin (k+1)) (f : (Fin (k+1) → ℝ) → ℝ)
    (z : ℝ × (Fin k → ℝ)) : ℝ :=
  f (Fin.insertNth (α := fun _ => ℝ) i z.1 z.2)

/-- Split off an arbitrary sparse coordinate, with both Fubini orientations available. -/
theorem splitLaw (h0 : 0 ≤ S) (h1 : S ≤ 1) (i : Fin (k+1))
    {f : (Fin (k+1) → ℝ) → ℝ} (hf : Continuous f) :
    Integrable (part i f) ((coordLaw S).prod (dataLaw k S)) ∧
    (∫ x, f x ∂dataLaw (k+1) S) =
      ∫ z, part i f z ∂((coordLaw S).prod (dataLaw k S)) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => ℝ) i
  have hp : MeasurePreserving e (dataLaw (k+1) S) ((coordLaw S).prod (dataLaw k S)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (k+1) => coordLaw S) i
  have he : part i f ∘ e = f := by
    change (f ∘ e.symm) ∘ e = f
    funext x; simp
  have h := hp.integrable_comp_emb e.measurableEmbedding (g := part i f)
  rw [he] at h
  refine ⟨h.mp (integrable_dataLaw h0 h1 hf), ?_⟩
  rw [← hp.integral_comp' (part i f)]
  exact congrArg (fun g => ∫ x, g x ∂dataLaw (k+1) S) he.symm

private def own (p : Params n (k+1)) (i : Fin (k+1)) (x : Fin (k+1) → ℝ) :=
  (x i - network p x i)^2

private def rest (p : Params n (k+1)) (i : Fin (k+1)) (x : Fin (k+1) → ℝ) :=
  ∑ j, (x (i.succAbove j) - network p x (i.succAbove j))^2

private theorem splitLoss (h0 : 0 ≤ S) (h1 : S ≤ 1) (p : Params n (k+1)) (i : Fin (k+1)) :
    taskLoss S p = (∫ x, own p i x ∂dataLaw (k+1) S) +
      ∫ x, rest p i x ∂dataLaw (k+1) S := by
  rw [← integral_add (integrable_dataLaw h0 h1 (f := own p i) (by unfold own network; fun_prop))
    (integrable_dataLaw h0 h1 (f := rest p i) (by unfold rest network; fun_prop))]
  unfold taskLoss
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => Fin.sum_univ_succAbove _ i

private theorem own_low (h0 : 0 ≤ S) (h1 : S < 1) (p : Params n (k+1)) (i : Fin (k+1))
    (ha : bound S ≤ (p.1ᵀ * p.1) i i) :
    coordVar S ≤ ∫ x, own p i x ∂dataLaw (k+1) S := by
  letI : Fact (0 ≤ S) := ⟨h0⟩
  letI : Fact (S ≤ 1) := ⟨h1.le⟩
  letI : IsProbabilityMeasure (dataLaw k S) := by unfold dataLaw; infer_instance
  obtain ⟨hi, he⟩ := splitLaw h0 h1.le i (f := own p i) (by unfold own network; fun_prop)
  rw [he, integral_prod_symm _ hi]
  have hlo (y : Fin k → ℝ) : coordVar S ≤ ∫ t, part i (own p i) (t,y) ∂coordLaw S := by
    let z := (∑ j, (p.1ᵀ * p.1) i (i.succAbove j) * y j) + p.2 i
    have heq (t : ℝ) : part i (own p i) (t,y) =
        (t - max ((p.1ᵀ * p.1) i i*t+z) 0)^2 := by
      simp only [part, own, network, Fin.insertNth_apply_same, Pi.add_apply, mulVec, dotProduct]
      rw [Fin.sum_univ_succAbove _ i]
      simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, z, add_assoc]
    simp_rw [heq]
    exact long_column h0 h1 ha z
  simpa using integral_mono (integrable_const _) hi.integral_prod_right hlo

private theorem own_erase (h0 : 0 ≤ S) (h1 : S ≤ 1) (p : Params n (k+1)) (i : Fin (k+1)) (t : ℝ) :
    (∫ x, own (eraseCol S p i t) i x ∂dataLaw (k+1) S) = coordVar S := by
  letI : Fact (0 ≤ S) := ⟨h0⟩
  letI : Fact (S ≤ 1) := ⟨h1⟩
  letI : IsProbabilityMeasure (dataLaw k S) := by unfold dataLaw; infer_instance
  obtain ⟨hi, he⟩ := splitLaw h0 h1 i (f := own (eraseCol S p i t) i) (by unfold own network; fun_prop)
  rw [he, integral_prod_symm _ hi]
  have heq (s : ℝ) (y : Fin k → ℝ) : part i (own (eraseCol S p i t) i) (s,y) =
      (s - (1-S)/2)^2 := by
    have hn : 0 ≤ (1-S)/2 := by linarith
    simp only [part, own, network, Pi.add_apply, mulVec, dotProduct, gram_erase,
      Fin.insertNth_apply_same, true_or, if_true, zero_mul, Finset.sum_const_zero, zero_add]
    simp [eraseCol, hn]
  simp_rw [heq, coordLaw_variance h0 h1]
  simp

private theorem rest_erase (S : ℝ) (p : Params n (k+1)) (i : Fin (k+1)) (t s : ℝ)
    (y : Fin k → ℝ) :
    part i (rest (eraseCol S p i t) i) (s,y) = part i (rest p i) (t,y) := by
  simp only [part, rest, Fin.insertNth_apply_succAbove]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [network, Pi.add_apply, mulVec, dotProduct]
  rw [Fin.sum_univ_succAbove _ i, Fin.sum_univ_succAbove _ i]
  simp only [gram_erase, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove,
    Fin.succAbove_ne, or_true, or_self, if_true, if_false, zero_mul, zero_add]
  simp only [eraseCol, Fin.succAbove_ne, if_false]
  simp only [add_assoc, add_comm, add_left_comm]

/-- Replace one large column by zero, adjust the biases of all surviving
rows at the same freeze, and raise neither loss nor penalty. -/
theorem delete_long (h0 : 0 ≤ S) (h1 : S < 1) (p : Params n (k+1)) (i : Fin (k+1))
    (ha : bound S ≤ (p.1ᵀ * p.1) i i) :
    ∃ t : ℝ, taskLoss S (eraseCol S p i t) ≤ taskLoss S p ∧
      interference (eraseCol S p i t).1 ≤ interference p.1 := by
  letI : Fact (0 ≤ S) := ⟨h0⟩
  letI : Fact (S ≤ 1) := ⟨h1.le⟩
  letI : IsProbabilityMeasure (dataLaw k S) := by unfold dataLaw; infer_instance
  obtain ⟨hi, he⟩ := splitLaw h0 h1.le i (f := rest p i) (by unfold rest network; fun_prop)
  obtain ⟨t, ht⟩ := exists_le_integral hi.integral_prod_left
  refine ⟨t, ?_, interference_erase _ _ _ _⟩
  rw [splitLoss h0 h1.le _ i, splitLoss h0 h1.le p i, own_erase h0 h1.le]
  refine add_le_add (own_low h0 h1 p i ha) ?_
  obtain ⟨hi', he'⟩ := splitLaw h0 h1.le i (f := rest (eraseCol S p i t) i)
    (by unfold rest network; fun_prop)
  rw [he', he, integral_prod _ hi', integral_prod _ hi]
  simp_rw [rest_erase]
  simpa using ht

end
end O44

#print axioms O44.delete_long
