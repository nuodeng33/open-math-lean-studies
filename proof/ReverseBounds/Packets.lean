module

public import BudgetAsymptotics.Gates

@[expose] public section

namespace MultiplicationBudget.ReverseBounds
open Polynomial
noncomputable section

open BudgetAsymptotics.Circuit

variable {ι K : Type} [Field K] {φ : (ι → ℝ) →+* K}
  {p q : ι → ℝ[X]} {P Q : K[X]} {n : ℕ}

/-- Coordinatewise specialization of an arbitrary family of finite programs.
Finite convolution uses no preliminary truncation. -/
def Tracks (φ : (ι → ℝ) →+* K) (p : ι → ℝ[X]) (P : K[X]) : Prop :=
  ∀ n, P.coeff n = φ (fun i => (p i).coeff n)

theorem Tracks.add (a : Tracks φ p P) (b : Tracks φ q Q) :
    Tracks φ (fun i => p i + q i) (P+Q) := by
  intro j
  simp only [coeff_add,a j,b j]
  exact (map_add φ (fun i => (p i).coeff j) (fun i => (q i).coeff j)).symm

theorem Tracks.smul (a : Tracks φ p P) (c : ι → ℝ) :
    Tracks φ (fun i => c i • p i) (φ c • P) := by
  intro j
  simp only [smul_eq_C_mul,coeff_C_mul,a j]
  exact (map_mul φ c (fun i => (p i).coeff j)).symm

theorem Tracks.mul (a : Tracks φ p P) (b : Tracks φ q Q) :
    Tracks φ (fun i => p i * q i) (P*Q) := by
  intro j
  let f := fun (k : ℕ × ℕ) (i : ι) => (p i).coeff k.1 * (q i).coeff k.2
  have he : (fun i => (p i * q i).coeff j) = ∑ k ∈ Finset.antidiagonal j, f k := by
    ext i
    rw [Finset.sum_apply,coeff_mul]
  rw [he,map_sum,coeff_mul]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [a,b]
  exact (map_mul φ (fun i => (p i).coeff k.1) (fun i => (q i).coeff k.2)).symm

theorem tracks_one (φ : (ι → ℝ) →+* K) : Tracks φ (fun _ => 1) 1 := by
  intro j
  by_cases hj : j = 0
  · simp [hj,show (fun _ : ι => (1:ℝ)) = 1 from rfl]
  simp [coeff_one,hj,show (fun _ : ι => (0:ℝ)) = 0 from rfl]

theorem tracks_X (φ : (ι → ℝ) →+* K) : Tracks φ (fun _ => X) X := by
  intro j
  by_cases hj : j = 1
  · simp [hj,show (fun _ : ι => (1:ℝ)) = 1 from rfl]
  simp [coeff_X,hj,show (fun _ : ι => (0:ℝ)) = 0 from rfl]

theorem Tracks.degree (h : Tracks φ p P) (hp : ∀ i, (p i).natDegree ≤ n) :
    P.natDegree ≤ n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [h,show (fun i => (p i).coeff j) = 0 by
    exact funext fun i => coeff_eq_zero_of_natDegree_lt ((hp i).trans_lt hj),map_zero]

def Realizes (φ : (ι → ℝ) →+* K) (V : ι → Space ℝ) (W : Space K) : Prop :=
  ∀ p : ι → ℝ[X], (∀ i, p i ∈ V i) → ∃ P ∈ W, Tracks φ p P

variable {V : ι → Space ℝ} {W : Space K}

theorem realizes_inputs (φ : (ι → ℝ) →+* K) :
    Realizes φ (fun _ => inputs ℝ) (inputs K) := by
  intro p hp
  choose a b h using fun i => Submodule.mem_span_pair.mp (hp i)
  have he : p = fun i => a i • (1:ℝ[X]) + b i • X := funext fun i => (h i).symm
  rw [he]
  exact ⟨_,Submodule.mem_span_pair.mpr ⟨φ a,φ b,rfl⟩,
    ((tracks_one φ).smul a).add ((tracks_X φ).smul b)⟩

theorem Realizes.adjoin (h : Realizes φ V W) (a : Tracks φ p P) :
    Realizes φ (fun i => BudgetAsymptotics.Circuit.adjoin (V i) (p i)) (BudgetAsymptotics.Circuit.adjoin W P) := by
  intro q hq
  choose x hx b hb using fun i => split_mem (hq i)
  obtain ⟨X,hX,ha⟩ := h x hx
  rw [show q = fun i => x i + b i • p i from funext hb]
  exact ⟨_,Submodule.add_mem _ (old_mem hX) (Submodule.smul_mem _ _ (new_mem W P)),
    ha.add (a.smul b)⟩

end
end MultiplicationBudget.ReverseBounds
