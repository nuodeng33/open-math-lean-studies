module

public import TensorFrontiers.TR10.Binding.Converter

/-! Transporting a single nonzero minor to every pair of positions. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Matrix Set
open scoped Classical

namespace TensorFrontiers.TR10.Binding

variable {d n r : ℕ}

/-- Relabel the witness with a permutation of tensor positions. -/
def moved (π : Equiv.Perm (Fin d)) (p : Probe d n r) : Probe d n r where
  k := π p.k
  weight := fun w => p.weight (w ∘ π)
  row := p.row
  col := p.col

theorem slab_moved {T : Tensor d n} (hs : Symmetric T)
    (i : Fin d) (p : Probe d n r) (π : Equiv.Perm (Fin d)) :
    slab (π i) (moved π p) T = slab i p T := by
  ext x y
  let e : Equiv.Perm (Word d n) :=
    { toFun := fun w => w ∘ π
      invFun := fun w => w ∘ π.symm
      left_inv := by intro w; funext t; simp
      right_inv := by intro w; funext t; simp }
  let f : Word d n → ℂ := fun w => p.weight w *
    T (Function.update (Function.update w i x) p.k (p.col y))
  change (∑ w, p.weight (w ∘ π) *
      T (Function.update (Function.update w (π i) x) (π p.k) (p.col y))) = ∑ w, f w
  rw [← Equiv.sum_comp e f]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hu : Function.update (Function.update (w ∘ π) i x) p.k (p.col y) =
      (Function.update (Function.update w (π i) x) (π p.k) (p.col y)) ∘ π := by
    funext t
    by_cases hk : t = p.k
    · simp [hk]
    by_cases hi : t = i
    · rw [Function.comp_apply, Function.update_of_ne hk,
        Function.update_of_ne (π.injective.ne hk)]
      simp [hi]
    rw [Function.comp_apply, Function.update_of_ne hk, Function.update_of_ne hi,
      Function.update_of_ne (π.injective.ne hk), Function.update_of_ne (π.injective.ne hi)]
    rfl
  change _ = p.weight (w ∘ π) * T (Function.update (Function.update (w ∘ π) i x) p.k (p.col y))
  rw [hu, hs]

theorem minor_moved {T : Tensor d n} (hs : Symmetric T)
    (i : Fin d) (p : Probe d n r) (π : Equiv.Perm (Fin d)) :
    minor (π i) (moved π p) T = minor i p T := by
  rw [minor, slab_moved hs, minor]
  rfl

theorem third_slot (hd : 3 ≤ d) (i k : Fin d) : ∃ a : Fin d, a ≠ i ∧ a ≠ k := by
  let z : Fin d := ⟨0, by omega⟩
  let o : Fin d := ⟨1, by omega⟩
  let t : Fin d := ⟨2, by omega⟩
  by_cases hz : z ≠ i ∧ z ≠ k
  · exact ⟨z, hz⟩
  by_cases ho : o ≠ i ∧ o ≠ k
  · exact ⟨o, ho⟩
  refine ⟨t, ?_⟩
  simp only [z, o, t, ne_eq, Fin.ext_iff] at hz ho ⊢
  omega

/-- One weighted slice with an invertible r-by-r minor suffices.
No membership assumptions are imposed on the chosen approximants. -/
theorem symBorder_of_minor {T : Tensor d n} (hd : 3 ≤ d)
    (hT : Border T r) (hs : Symmetric T)
    (i : Fin d) (p : Probe d n r) (hi : p.k ≠ i) (hp : (minor i p T).det ≠ 0) :
    SymBorder T r := by
  obtain ⟨a, hai, hak⟩ := third_slot hd i p.k
  refine symBorder_of_links hT hs a ?_
  intro j hja
  let π := Equiv.swap i j
  have hπi : π i = j := Equiv.swap_apply_left _ _
  have hπa : π a = a := Equiv.swap_apply_of_ne_of_ne hai hja.symm
  refine ⟨moved π p, ?_, ?_, ?_⟩
  · change π p.k ≠ a
    exact fun h => hak (π.injective (hπa.trans h.symm))
  · change π p.k ≠ j
    exact fun h => hi (π.injective (h.trans hπi.symm))
  · rw [← hπi, minor_moved hs]
    exact hp

end TensorFrontiers.TR10.Binding
