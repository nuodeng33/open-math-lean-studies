module

public import TensorFrontiers.TR10.Entrywise
public import TensorFrontiers.TR10.Concrete
public import TensorFrontiers.TR10.Stability.Every

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Filter Topology Matrix
open scoped Classical
namespace Palomar.TR10

theorem answer :
    ¬ (∀ d n : ℕ, 3 ≤ d → 2 ≤ n →
    ∀ T : (Fin d → Fin n) → ℂ,
      (∀ (π : Equiv.Perm (Fin d)) (a : Fin d → Fin n), T (a ∘ π) = T a) →
      ∀ r s : ℕ,
        IsLeast {q : ℕ | ∃ z : ℕ → Fin q → Fin d → Fin n → ℂ, ∀ a : Fin d → Fin n,
          Tendsto (fun t => ∑ j, ∏ i, z t j i (a i)) atTop (𝓝 (T a))} r →
        IsLeast {q : ℕ | ∃ w : ℕ → Fin q → ℂ, ∃ v : ℕ → Fin q → Fin n → ℂ,
          ∀ a : Fin d → Fin n,
            Tendsto (fun t => ∑ j, w t j * ∏ i, v t j (a i)) atTop (𝓝 (T a))} s →
        r = s) := TensorFrontiers.TR10.answer

theorem explicit_counterexample :
    ∃ U : (Fin 3 → Fin 9215) → ℂ,
      (∀ a, ∃ z : ℚ, (z : ℂ) = U a) ∧
      (∀ (π : Equiv.Perm (Fin 3)) (a : Fin 3 → Fin 9215), U (a ∘ π) = U a) ∧
      LinearIndependent ℂ (fun i : Fin 9215 => fun j k : Fin 9215 => U ![i,j,k]) ∧
      IsLeast {q : ℕ | ∃ z : ℕ → Fin q → Fin 3 → Fin 9215 → ℂ, ∀ a : Fin 3 → Fin 9215,
        Tendsto (fun t => ∑ j, ∏ i, z t j i (a i)) atTop (𝓝 (U a))} 9215 ∧
      ∃ s : ℕ, IsLeast {q : ℕ | ∃ w : ℕ → Fin q → ℂ, ∃ v : ℕ → Fin q → Fin 9215 → ℂ,
        ∀ a : Fin 3 → Fin 9215,
          Tendsto (fun t => ∑ j, w t j * ∏ i, v t j (a i)) atTop (𝓝 (U a))} s ∧
      9215 < s ∧ s ≤ 36860 := ⟨TensorFrontiers.TR10.Concrete.cubic, TensorFrontiers.TR10.Concrete.ranks⟩

theorem every_dimension {m : ℕ} (hm : 9215 ≤ m) :
    ∃ U : (Fin 3 → Fin m) → ℂ,
      (∀ a, ∃ z : ℚ, (z : ℂ) = U a) ∧
      (∀ (π : Equiv.Perm (Fin 3)) (a : Fin 3 → Fin m), U (a ∘ π) = U a) ∧
      LinearIndependent ℂ (fun i : Fin m => fun j k : Fin m => U ![i,j,k]) ∧
      IsLeast {q : ℕ | ∃ z : ℕ → Fin q → Fin 3 → Fin m → ℂ, ∀ a : Fin 3 → Fin m,
        Tendsto (fun t => ∑ j, ∏ i, z t j i (a i)) atTop (𝓝 (U a))} m ∧
      ∃ s : ℕ, IsLeast {q : ℕ | ∃ w : ℕ → Fin q → ℂ, ∃ v : ℕ → Fin q → Fin m → ℂ,
        ∀ a : Fin 3 → Fin m,
          Tendsto (fun t => ∑ j, w t j * ∏ i, v t j (a i)) atTop (𝓝 (U a))} s ∧
      m < s ∧ s ≤ 4*m := TensorFrontiers.TR10.Stability.every_dimension hm

end Palomar.TR10
