module

public import TensorFrontiers.TR10.Cubic.Verify.Curve

/-! Recovering a cubic from one coordinate per tetrahedron. -/

@[expose] public section
set_option autoImplicit false
namespace TensorFrontiers.TR10.Concrete

open Cubic Cubic.Verify Matrix

/-- A tetrahedron introducing a new vertex gives up its auxiliary coordinate.
The other tetrahedra retain their own auxiliary coordinates. -/
structure Plan (n m : ℕ) where
  seed : Finset (Fin n)
  source : Fin n → Fin m
  slot : Fin n → Fin 4
  level : Fin n → ℕ
  vertex : Fin m → Fin n

namespace Plan

variable {n m : ℕ} (D : Plan n m)

def takeVertex (u : Fin m) : Prop :=
  D.source (D.vertex u) = u ∧ D.vertex u ∉ D.seed

instance (u : Fin m) : Decidable (D.takeVertex u) := by
  unfold takeVertex
  infer_instance

def row (u : Fin m) : Fin n ⊕ Fin m :=
  if D.takeVertex u then .inl (D.vertex u) else .inr u

theorem row_injective : Function.Injective D.row := by
  have h : Function.LeftInverse (Sum.elim D.source id) D.row := by
    intro u
    unfold row
    split
    · exact (show D.takeVertex u from by assumption).1
    rfl
  exact h.injective

theorem skip_seed : ∀ i ∈ D.seed, ∀ j, D.row j ≠ .inl i := by
  intro i hi j
  unfold row
  split
  · rename_i h
    intro he
    exact h.2 ((Sum.inl.inj he).symm ▸ hi)
  simp

theorem skip_label : ∀ u, D.takeVertex u → ∀ j, D.row j ≠ .inr u := by
  intro u hu j
  unfold row
  split
  · simp
  rename_i h
  intro he
  exact h ((Sum.inr.inj he).symm ▸ hu)

variable (F : Fin m → Fin 4 → Fin n)

def earlier (i : Fin n) (k : Fin 4) : Bool :=
  let j := F (D.source i) k
  decide (j = i) || decide (D.level j < D.level i)

def valid (i : Fin n) : Bool :=
  decide (i ∈ D.seed) ||
    (decide (D.vertex (D.source i) = i) &&
     decide (F (D.source i) (D.slot i) = i) &&
     D.earlier F i 0 && D.earlier F i 1 && D.earlier F i 2 && D.earlier F i 3)

theorem step (h : ∀ i, D.valid F i = true) {i : Fin n} (hi : i ∉ D.seed) :
    D.takeVertex (D.source i) ∧ F (D.source i) (D.slot i) = i ∧
    ∀ k, F (D.source i) k = i ∨ D.level (F (D.source i) k) < D.level i := by
  have hv := h i
  simp only [valid,earlier,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hv
  obtain ⟨⟨⟨⟨⟨he,hs⟩,h₀⟩,h₁⟩,h₂⟩,h₃⟩ := hv.resolve_left hi
  refine ⟨?_,hs,?_⟩
  · unfold takeVertex
    rw [he]
    exact ⟨rfl,hi⟩
  intro k
  fin_cases k
  · exact h₀
  · exact h₁
  · exact h₂
  exact h₃

theorem propagate {p : Fin m → Fin n → ℂ}
    (hp : ∀ u i, p u i ≠ 0 ↔ ∃ j, F u j = i)
    (h : ∀ i, D.valid F i = true) (x : Fin n → ℂ)
    (hz : ∀ u, D.takeVertex u → p u ⬝ᵥ x = 0) (hs : ∀ i ∈ D.seed, x i = 0) :
    ∀ i, x i = 0 := by
  suffices ∀ r, ∀ i, D.level i < r → x i = 0 from fun i =>
    this _ i (Nat.lt_succ_self _)
  intro r
  induction r with
  | zero => exact fun i hi => (Nat.not_lt_zero _ hi).elim
  | succ r ih =>
    intro i hi
    by_cases hseed : i ∈ D.seed
    · exact hs _ hseed
    obtain ⟨hu,hslot,hold⟩ := D.step F h hseed
    have he := hz (D.source i) hu
    unfold dotProduct at he
    rw [Fintype.sum_eq_single i] at he
    · exact (mul_eq_zero.mp he).resolve_left ((hp _ _).mpr ⟨_,hslot⟩)
    intro j hj
    by_cases hjp : p (D.source i) j = 0
    · exact mul_eq_zero_of_left hjp _
    obtain ⟨k,rfl⟩ := (hp _ _).mp hjp
    exact mul_eq_zero_of_right _ (ih _ (lt_of_lt_of_le ((hold k).resolve_left hj)
      (Nat.le_of_lt_succ hi)))

end Plan
end TensorFrontiers.TR10.Concrete
