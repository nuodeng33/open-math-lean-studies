module

public import DiscreteKKT

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology
open scoped RealInnerProductSpace
namespace Dictionary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m : ℕ} {U : Dict E m} {y : E} {z : Code m} {lam : ℝ}

namespace Algebraic
variable {ι : Type*} [Fintype ι]

def Lowest (lam : ℝ) (X : ι → E) (p : ι → ℝ) (A : Fin m → E) (r : ℝ) : Prop :=
  Graph lam X p A r ∧ ∀ B : Fin m → E, ∀ s, Graph lam X p B s → r ≤ s

def Match (V A : Fin m → E) (ε : ℝ) : Prop :=
  ∃ τ : Equiv.Perm (Fin m), ∀ i, 1 - ε ≤ ⟪A (τ i), V i⟫

def Mix (lam : ℝ) (X : ι → E) (p : ι → ℝ) (V A : Fin m → E) (ε δ : ℝ) : Prop :=
  ∃ j, (∃ k, 0 < p k ∧ ∃ z, Stationary lam (X k) A z ∧ 0 < z j) ∧
    ∃ i l, i < l ∧
      (∃ a b : ℝ, δ ≤ a ∧ δ ≤ b ∧ 0 ≤ ε ∧
        ⟪A j - (a • V i + b • V l), A j - (a • V i + b • V l)⟫ ≤ ε^2) ∧
      ⟪A j,V i⟫ ≤ 1 - δ ∧ ⟪A j,V l⟫ ≤ 1 - δ

theorem dist_squared {x y : E} {ε : ℝ} :
    dist x y ≤ ε ↔ 0 ≤ ε ∧ ⟪x-y,x-y⟫ ≤ ε^2 := by
  rw [real_inner_self_eq_norm_sq,dist_eq_norm]
  constructor
  · intro h
    exact ⟨(norm_nonneg _).trans h, pow_le_pow_left₀ (norm_nonneg _) h 2⟩
  rintro ⟨h,h'⟩
  nlinarith [norm_nonneg (x-y)]

theorem euclidean_product {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪x,y⟫ = ∑ i, x i * y i := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace ι] [MeasurableSingletonClass ι]
variable (X : ι → E) (ν : Measure ι) [IsFiniteMeasure ν]

theorem lowest (hl : 0 < lam) {A : Fin m → E} {r : ℝ} :
    Lowest lam X (fun i => ν.real {i}) A r ↔
      ∃ U : Dict E m, raw U = A ∧ r = objective lam (ν.map X) U ∧ Optimal lam (ν.map X) U := by
  constructor
  · rintro ⟨hg,h⟩
    obtain ⟨U,rfl,rfl⟩ := (graph X ν hl).mp hg
    exact ⟨U,rfl,rfl,fun W => h _ _ ((graph X ν hl).mpr ⟨W,rfl,rfl⟩)⟩
  rintro ⟨U,rfl,rfl,ho⟩
  refine ⟨(graph X ν hl).mpr ⟨U,rfl,rfl⟩,fun B s hB => ?_⟩
  obtain ⟨W,rfl,rfl⟩ := (graph X ν hl).mp hB
  exact ho W

theorem unique_value [FiniteDimensional ℝ E] [Nonempty (Dir E)] (hl : 0 < lam) (m : ℕ) :
    ∃! r, ∃ A : Fin m → E, Lowest lam X (fun i => ν.real {i}) A r := by
  obtain ⟨U,hu⟩ := optimal_exists hl (discrete_moment X ν) m
  refine ⟨_,⟨_,(lowest X ν hl).mpr ⟨U,rfl,rfl,hu⟩⟩,?_⟩
  rintro r ⟨A,hA⟩
  obtain ⟨V,_,rfl,hv⟩ := (lowest X ν hl).mp hA
  exact le_antisymm (hv U) (hu V)

theorem mix_iff (hl : 0 < lam) (V U : Dict E m) (ε δ : ℝ) :
    Mix lam X (fun i => ν.real {i}) (raw V) (raw U) ε δ ↔
      LiveMerge lam (ν.map X) V U ε δ := by
  unfold Mix LiveMerge Merges
  simp_rw [discrete_live X ν,stationary hl,dist_squared]
  rfl

theorem universal (hl : 0 < lam) (P : (Fin m → E) → Prop) :
    (∀ U, Optimal lam (ν.map X) U → P (raw U)) ↔
      ∀ A : Fin m → E, ∀ r, Lowest lam X (fun i => ν.real {i}) A r → P A := by
  constructor
  · intro hp A r h
    obtain ⟨U,rfl,_,hu⟩ := (lowest X ν hl).mp h
    exact hp U hu
  exact fun hp U h => hp _ _ ((lowest X ν hl).mpr ⟨U,rfl,rfl,h⟩)

theorem recovery_test (hl : 0 < lam) (V : Dict E m) (ε : ℝ) :
    (∀ U, Optimal lam (ν.map X) U → Recovers V U ε) ↔
      ∀ A : Fin m → E, ∀ r, Lowest lam X (fun i => ν.real {i}) A r → Match (raw V) A ε :=
  universal X ν hl (fun A => Match (raw V) A ε)

theorem merge_test (hl : 0 < lam) (V : Dict E m) (ε δ : ℝ) :
    (∀ U, Optimal lam (ν.map X) U → LiveMerge lam (ν.map X) V U ε δ) ↔
      ∀ A : Fin m → E, ∀ r, Lowest lam X (fun i => ν.real {i}) A r →
        Mix lam X (fun i => ν.real {i}) (raw V) A ε δ := by
  rw [← universal X ν hl (fun A => Mix lam X (fun i => ν.real {i}) (raw V) A ε δ)]
  simp_rw [mix_iff X ν hl]

#print axioms unique_value
#print axioms recovery_test
#print axioms merge_test
end Algebraic
end Dictionary
