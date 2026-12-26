module

public import TensorFrontiers.TR10.Cubic.Verify.Witness
public import TensorFrontiers.TR10.Cubic.Compress

/-! A criterion for an explicit basis of first slices, using omitted vertices and faces. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped Classical

namespace TensorFrontiers.TR10.Concrete

open Cubic Cubic.Verify Cubic.Normalize

variable {n m : ℕ}

/-- Interpolation removes the three prescribed values without changing any face evaluation. -/
private theorem propagate (w : Witness n m) (K : Finset (Fin n)) (hk : K.card = 3)
    (S : Fin m → Prop)
    (hz : ∀ x : Fin n → ℂ, (∀ u, S u → w.p u ⬝ᵥ x = 0) →
      (∀ i ∈ K, x i = 0) → ∀ i, x i = 0)
    (x : Fin n → ℂ) (hx : ∀ u, S u → w.p u ⬝ᵥ x = 0) :
    ∀ u, w.p u ⬝ᵥ x = 0 := by
  obtain ⟨q,hq⟩ := on_three K hk x
  let z := fun i : Fin n => Upper.eval q (Upper.Check.θ i)
  have he (u : Fin m) : w.p u ⬝ᵥ z = 0 := w.signed.balanced.eval_zero q u
  have h : x - z = 0 := by
    apply funext
    apply hz
    · intro u hu
      rw [dotProduct_sub,hx u hu,he,sub_zero]
    exact fun i hi => sub_eq_zero.mpr (hq i hi).symm
  rw [sub_eq_zero.mp h]
  exact he

/-- In a relation among the retained slices, the mixed block recovers the vertex
coefficients. The remaining square relation then recovers the face coefficients. -/
private theorem relation_zero (w : Witness n m) (H : Cube (Fin n))
    (K : Finset (Fin n)) (hk : K.card = 3) (S : Fin m → Prop)
    (hz : ∀ x : Fin n → ℂ, (∀ u, S u → w.p u ⬝ᵥ x = 0) →
      (∀ i ∈ K, x i = 0) → ∀ i, x i = 0)
    (b : Fin n ⊕ Fin m → ℂ) (hl : ∀ i ∈ K, b (.inl i) = 0)
    (hr : ∀ u, S u → b (.inr u) = 0)
    (h : ∀ j k, (∑ i, b i * Normalize.extend H w.p i j k) = 0) :
    ∀ i, b i = 0 := by
  have hx (i : Fin n) : b (.inl i) = 0 := by
    refine hz (fun l => b (.inl l)) ?_ hl i
    intro u _
    have hm : (∑ l, b (.inl l) * (w.p u l * w.p u (w.F u 0))) = 0 := by
      simpa only [Fintype.sum_sum_type, Normalize.extend, mul_zero, sum_const_zero, add_zero]
        using h (.inr u) (.inl (w.F u 0))
    have he : (w.p u ⬝ᵥ fun l => b (.inl l)) * w.p u (w.F u 0) = 0 := by
      rw [dotProduct, Finset.sum_mul, ← hm]
      exact Finset.sum_congr rfl fun _ _ => by ac_rfl
    exact (mul_eq_zero.mp he).resolve_right (w.signed.incidence u 0)
  let y := fun u : Fin m => b (.inr u) / w.c u
  have hy : y ∈ LinearMap.ker (squareMap w.p w.c) := by
    rw [LinearMap.mem_ker]
    funext i j
    have hs : (∑ u, b (.inr u) * (w.p u i * w.p u j)) = 0 := by
      simpa only [Fintype.sum_sum_type, Normalize.extend, hx, zero_mul, sum_const_zero, zero_add]
        using h (.inl i) (.inl j)
    change (∑ u, w.c u * y u * w.p u i * w.p u j) = 0
    rw [← hs]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [show w.c u * y u = b (.inr u) from mul_div_cancel₀ _ (w.signed.nonzero u), mul_assoc]
  obtain ⟨x,he⟩ := w.exactSquares hy
  have hev (u : Fin m) : w.p u ⬝ᵥ x = y u := congrFun he u
  have hall := propagate w K hk S hz x (by
    intro u hu
    rw [hev, show y u = b (.inr u) / w.c u from rfl, hr u hu, zero_div])
  rintro (i|u)
  · exact hx i
  exact (div_eq_zero_iff.mp ((hev u).symm.trans (hall u))).resolve_right (w.signed.nonzero u)

/-- Any injective enumeration omitting the three seed vertices and a set of
faces that propagates their values gives independent first slices. -/
theorem basis {k : ℕ} [NeZero m] (w : Witness n m) (e : Fin k ≃ Fin n ⊕ Fin m)
    (row : Fin m → Fin n ⊕ Fin m) (hi : Function.Injective row)
    (K : Finset (Fin n)) (hk : K.card = 3) (S : Fin m → Prop)
    (hl : ∀ i ∈ K, ∀ j, row j ≠ .inl i) (hr : ∀ u, S u → ∀ j, row j ≠ .inr u)
    (hz : ∀ x : Fin n → ℂ, (∀ u, S u → w.p u ⬝ᵥ x = 0) →
      (∀ i ∈ K, x i = 0) → ∀ i, x i = 0) :
    LinearIndependent ℂ (Cubic.Compress.flat (encode e w.data.T) ∘ (e.symm ∘ row)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro a ha
  let b := Function.extend row a 0
  have hb (i) (h : i ∉ Set.range row) : b i = 0 :=
    Function.extend_apply' (f := row) a 0 i h
  have hsum (j k : Fin n ⊕ Fin m) : (∑ i, b i * w.data.T i j k) = 0 := by
    calc
      _ = ∑ u, a u * w.data.T (row u) j k := by
        symm
        apply Fintype.sum_of_injective row hi
        · intro i h
          rw [hb i h,zero_mul]
        intro u
        rw [show b (row u) = a u from hi.extend_apply a 0 u]
      _ = 0 := by
        have h := congrFun (congrFun ha (e.symm j)) (e.symm k)
        simpa [Finset.sum_apply, Cubic.Compress.flat, encode] using h
  have hzero := relation_zero w w.data.H K hk S hz b
    (fun i h => hb _ (fun ⟨j,hj⟩ => hl i h j hj))
    (fun u h => hb _ (fun ⟨j,hj⟩ => hr u h j hj)) hsum
  exact fun j => (hi.extend_apply a 0 j).symm.trans (hzero (row j))

end TensorFrontiers.TR10.Concrete
