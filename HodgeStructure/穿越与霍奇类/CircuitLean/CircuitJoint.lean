import CircuitBlock

/-! The replacement column is determined by the coordinates of the common labels.
No assumption that its multiple already belongs to the ordinary span is needed. -/

namespace CircuitLabels
open Finset
noncomputable section

variable {I V : Type*} [Fintype I] [LinearOrder I] [AddCommGroup V]
    {f : Row I → V} {g : V} {n : ℕ}

def Coordinates (f : Row I → V) (n : ℕ) (g : V) : Prop :=
  ∃ (D E : I → I → V) (H Z : I → V),
    (∀ i, f (pair i i) = (n : ℤ) • H i + D i i) ∧
    (∀ i j, i < j → f (pair i j) = (D i j + D j i) - (n : ℤ) • E i j) ∧
    (∀ i, ∑ j, D i j = (n : ℤ) • Z i) ∧
    g = (∑ i, (H i + Z i)) - half E

theorem half_sub {D E : I → I → V}
    (h : ∀ i j, i < j → f (pair i j) = (D i j + D j i) - (n : ℤ) • E i j) :
    half (fun i j => f (pair i j)) =
      half (fun i j => D i j + D j i) - (n : ℤ) • half E := by
  unfold half
  simp only [smul_sum]
  rw [←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [←sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  by_cases lt : i < j
  · simp [lt,h i j lt]
  · simp [lt]

theorem accounted (h : Coordinates f n g) (r : I) :
    Lift f n g r (residual 1) := by
  classical
  obtain ⟨D,E,H,Z,hf,he,hd,eq⟩ := h
  refine ⟨?_,residual_pair _ _ _,?_⟩
  · intro m hn
    by_cases h : ∃ i j, m = pair i j
    · obtain ⟨i,j,rfl⟩ := h
      exact (pair_hit i j).1
    · exact (hn (by simp [residual,h])).elim
  · rw [sum_half,half_sub he,eq,smul_sub,sum_add_distrib,smul_add]
    have hD := sum_two D
    simp only [hd,←smul_sum] at hD
    simp only [hf,sum_add_distrib,←smul_sum]
    rw [←hD]
    abel

theorem joint_result [Module.IsTorsionFree ℤ V] (r : I)
    {f₀ : Row I → V} (hn : 1 < n)
    (hs₀ : Off f₀ n) (free : ∀ p : ℕ, p.Prime → p ∣ n → ∀ S q, TensorTests f₀ p S q)
    (hs : Off f n) (hc : ∀ p : ℕ, p.Prime → p ∣ n → JointTests f p g)
    (coord : Coordinates f n g)
    (P₀ P : AddSubgroup V)
    (base₀ : ∀ m, Valid m → f₀ m ∈ P₀)
    (base : ∀ m, Valid m → f m ∈ P)
    (cycle : ∃ z ∈ P, Ordinary f (g-z)) :
    (∀ x, Saturation f₀ x → x ∈ P₀ ∧ Ordinary f₀ x) ∧
    (∀ x, Saturation f x → x ∈ P) ∧
    (∀ x, Saturation f x → ∃ z : ℤ, Ordinary f (x-z • g)) ∧
    (∀ z : ℤ, Ordinary f (z • g) ↔ (n : ℤ) ∣ z) ∧ Saturation f g ∧ ¬Ordinary f g :=
  complete hn hs₀ free hs hc (accounted coord r) P₀ P base₀ base cycle

end
end CircuitLabels
