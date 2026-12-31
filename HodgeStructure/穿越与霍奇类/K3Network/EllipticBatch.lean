import EllipticSpan

noncomputable section
open scoped Classical
namespace KSElliptic
open Module

structure Batch (V : Type) [AddCommGroup V] [Module ℝ V] where
  sys : System (Fin 512) V
  plans : List (Tree sys)
  pos : plans ≠ []

variable {V : Type} [AddCommGroup V] [Module ℝ V]

def space : List (Batch V) → Submodule ℝ V
  | [] => ⊥
  | B :: L => join B.plans ⊔ space L

def total : List (Batch V) → ℕ
  | [] => 0
  | B :: L => B.plans.length + total L

def singles : List (Batch V) → ℕ
  | [] => 0
  | B :: L => (if B.plans.length = 1 then 1 else 0) + singles L

theorem account (L : List (Batch V)) :
    singles L ≤ L.length ∧ L.length ≤ total L ∧
        (singles L = L.length → total L = L.length) := by
  induction L with
  | nil => simp [singles,total]
  | cons B L ih =>
    have := List.length_pos_of_ne_nil B.pos
    simp only [singles,total,List.length_cons]
    split <;> omega

variable [FiniteDimensional ℝ V]

theorem combined (L : List (Batch V)) :
    finrank ℝ (space L) ≤ 2 * total L + singles L := by
  induction L with
  | nil => rw [space,finrank_bot]; exact Nat.zero_le _
  | cons B L ih =>
    have h1 := rankCover B.plans 0
    have h2 := Submodule.finrank_add_le_finrank_add_finrank (join B.plans) (space L)
    rw [space,total,singles]
    omega

theorem exactEach (L : List (Batch V))
    (h : finrank ℝ (space L) = 2 * total L + singles L) :
    ∀ B ∈ L, finrank ℝ (join B.plans) =
      2 * B.plans.length + (if B.plans.length = 1 then 1 else 0) := by
  induction L with
  | nil => simp
  | cons B L ih =>
    have h1 := rankCover B.plans 0
    have h2 := Submodule.finrank_add_le_finrank_add_finrank (join B.plans) (space L)
    have h3 := combined L
    rw [space,total,singles] at h
    intro C hc
    rcases List.mem_cons.mp hc with rfl | hh
    · omega
    · exact ih (by omega) C hh

end KSElliptic