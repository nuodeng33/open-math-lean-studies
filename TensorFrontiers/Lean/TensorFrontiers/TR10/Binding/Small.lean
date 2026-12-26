module

public import TensorFrontiers.TR10.Binding.Fibers

/-! The rank-two boundary case without any slice assumption. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Matrix Set
open scoped Classical

namespace TensorFrontiers.TR10.Binding

variable {d n r : ℕ}

theorem entry_same (T : Tensor d n) (i k : Fin d) (hi : k ≠ i) (w : Word d n)
    (x : Fin n) : entry T i k w x (w k) = T (Function.update w i x) := by
  unfold entry
  have h : Function.update w i x k = w k := Function.update_of_ne hi _ _
  rw [← h, Function.update_eq_self]

theorem fiber_ratio {T : Tensor d n} (hs : Symmetric T)
    {i k : Fin d} (hi : k ≠ i) (h : Vanish T i k) (u : Word d n) (hu : T u ≠ 0) :
    ∃ (t : Fin n) (f : Fin n → ℂ), ∀ w x,
      T (Function.update w i x) = f x * T (Function.update w i t) := by
  have hne : entry T i k u (u i) (u k) ≠ 0 := by
    rwa [entry_same T i k hi, Function.update_eq_self]
  have hne' : entry T i k u (u k) (u i) ≠ 0 := by
    rwa [entry_symm hs i k hi u (u k) (u i)]
  have ht : entry T i k u (u i) (u i) ≠ 0 := by
    intro he
    have hq := pure_relation h u (u i) (u k) (u k)
    rw [he, zero_mul] at hq
    exact mul_ne_zero hne' hne hq.symm
  let a := entry T i k u (u i) (u i)
  refine ⟨u i, fun x => a⁻¹ * entry T i k u x (u i), ?_⟩
  intro w x
  have he := fiber_relation hs hi h u (u i) ht w x (w k)
  rw [entry_same T i k hi, entry_same T i k hi] at he
  rw [mul_assoc, ← he]
  exact (inv_mul_cancel_left₀ ht _).symm

theorem every_ratio {T : Tensor d n} (hs : Symmetric T)
    (i : Fin d) (t : Fin n) (f : Fin n → ℂ)
    (hf : ∀ w x, T (Function.update w i x) = f x * T (Function.update w i t))
    (j : Fin d) (w : Word d n) (x : Fin n) :
    T (Function.update w j x) = f x * T (Function.update w j t) := by
  let π := Equiv.swap i j
  have he (y : Fin n) :
      T (Function.update w j y) = T (Function.update (w ∘ π) i y) := by
    have hπ : π i = j := Equiv.swap_apply_left _ _
    rw [← Function.update_comp_eq_of_injective w π.injective, hπ, hs]
  rw [he x, he t, hf]

theorem power_of_ratio {T : Tensor d n} (t : Fin n) (f : Fin n → ℂ)
    (hf : ∀ i w x, T (Function.update w i x) = f x * T (Function.update w i t)) :
    ∃ c : ℂ, ∀ w, T w = c * ∏ j, f (w j) := by
  have partial_product (s : Finset (Fin d)) (w : Word d n) :
      T w = (∏ j ∈ s, f (w j)) * T (fun j => if j ∈ s then t else w j) := by
    induction s using Finset.induction_on generalizing w with
    | empty => simp
    | @insert i s hi ih =>
      have hprod : (∏ j ∈ s, f (Function.update w i t j)) = ∏ j ∈ s, f (w j) := by
        refine Finset.prod_congr rfl fun j hj => ?_
        rw [Function.update_of_ne (show j ≠ i by rintro rfl; exact hi hj)]
      have hword : (fun j => if j ∈ s then t else Function.update w i t j) =
          (fun j => if j ∈ insert i s then t else w j) := by
        funext j
        by_cases hji : j = i
        · simp [hji]
        simp [hji]
      have he := hf i w (w i)
      rw [Function.update_eq_self] at he
      rw [he, ih (Function.update w i t), hprod, hword, Finset.prod_insert hi, mul_assoc]
  refine ⟨T (fun _ => t), fun w => ?_⟩
  rw [mul_comm]
  simpa using partial_product univ w

theorem symBorder_of_power {T : Tensor d n} (r : ℕ) (hr : 0 < r)
    (c : ℂ) (f : Fin n → ℂ) (hp : ∀ w, T w = c * ∏ j, f (w j)) :
    SymBorder T r := by
  let j₀ : Fin r := ⟨0, hr⟩
  let b : Powers n r := (fun j => if j = j₀ then c else 0, fun _ => f)
  refine subset_closure (s := Set.range (powers d (n := n) (r := r))) ⟨b, ?_⟩
  funext w
  simp [powers, b, hp w]

theorem zero_symBorder (d n r : ℕ) : SymBorder (0 : Tensor d n) r := by
  refine subset_closure (s := Set.range (powers d (n := n) (r := r)))
    ⟨(fun _ => 0, fun _ _ => 0), ?_⟩
  funext w
  simp [powers]

theorem nonzero_word {T : Tensor d n} (h : T ≠ 0) : ∃ w, T w ≠ 0 := by
  by_contra! hn
  exact h (funext hn)

theorem symBorder_two {T : Tensor d n}
    (hd : 3 ≤ d) (hs : Symmetric T) (hT : Border T 2) : SymBorder T 2 := by
  by_cases hz : T = 0
  · rw [hz]
    exact zero_symBorder _ _ _
  let i : Fin d := ⟨0, by omega⟩
  let k : Fin d := ⟨1, by omega⟩
  have hi : k ≠ i := by simp [k, i, Fin.ext_iff]
  rcases symBorder_or_vanish hd hT hs i k hi with h | h
  · exact h
  obtain ⟨u, hu⟩ := nonzero_word hz
  obtain ⟨t, f, hf⟩ := fiber_ratio hs hi h u hu
  obtain ⟨c, hc⟩ := power_of_ratio t f (every_ratio hs i t f hf)
  exact symBorder_of_power _ (by decide) c f hc

theorem symBorder_one {T : Tensor d n}
    (hd : 3 ≤ d) (hs : Symmetric T) (hT : Border T 1) : SymBorder T 1 := by
  by_cases hz : T = 0
  · rw [hz]
    exact zero_symBorder _ _ _
  obtain ⟨w, hw⟩ := nonzero_word hz
  let i : Fin d := ⟨0, by omega⟩
  let k : Fin d := ⟨1, by omega⟩
  have hi : k ≠ i := by simp [k, i, Fin.ext_iff]
  let p : Probe d n 1 := ⟨k, unitWord w, fun _ => w i, fun _ => w k⟩
  refine symBorder_of_minor hd hT hs i p hi ?_
  rw [Matrix.det_fin_one]
  change weighted T i k (unitWord w) (w i) (w k) ≠ 0
  rwa [weighted_unit, entry_same T i k hi, Function.update_eq_self]

theorem symBorder_zero {T : Tensor d n} (hT : Border T 0) : SymBorder T 0 := by
  have ht : T = 0 := by
    refine (closure_minimal ?_ (isClosed_singleton (x := (0 : Tensor d n)))) hT
    rintro _ ⟨A, rfl⟩
    show cp A = 0
    funext w
    simp [cp]
  rw [ht]
  exact zero_symBorder _ _ _

theorem symBorder_small {T : Tensor d n} (hd : 3 ≤ d)
    (hs : Symmetric T) (hr : r ≤ 2) (hT : Border T r) : SymBorder T r := by
  rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl
  · exact symBorder_zero hT
  · exact symBorder_one hd hs hT
  · exact symBorder_two hd hs hT

end TensorFrontiers.TR10.Binding
