module

public import LogRank.BlockQuadBuild
public import LogRank.BlockQuadEstimate

/-! All parameters refer to genuine linear sign coordinates. The splitting matrices may vary freely with the anchor. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.BlockComm

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real BlockTilt BlockQuad ColumnCost
variable {s t l α β ρ γ : ℝ}

variable [Fintype I] [Fintype X] [Fintype Y] {f : X → Y → Bool}
 {a : X → I → ℝ} {B : Y → I → ℝ}

structure Labels (f : X → Y → Bool) (a : X → I → ℝ) (B : Y → I → ℝ) (h : ℕ) : Prop where
  card : Fintype.card I ≤ 2^h
  unit : ∀ i, a i ⬝ᵥ a i = 1
  sign : ∀ i y, B y ⬝ᵥ a i = Paths.signed f i y
  second : Upper B (Fintype.card Y)

def Solves (a : X → I → ℝ) (x : X) (k : ℕ) : Prop :=
  ∃ R D, Expands a x R D ∧ Price R D k

def Available (f : X → Y → Bool) (h k q : ℕ) :=
  ∃ (I : Type) (_ : Fintype I) (a : X → I → ℝ) (B : Y → I → ℝ),
    Labels f a B h ∧ Fintype.card X ≤ 2^q*(univ.filter fun x => Solves a x k).card

def slots (h k : ℕ) := 32*(h+2)*k
def bits (h k : ℕ) := (h+1)*(slots h k+1)*(h+1)
def rate (k : ℕ) : ℝ := 1/(16*k)

theorem rate_ok (hk : 0 < k) :
    0 ≤ rate k ∧ rate k ≤ 1 ∧ 16 * rate k * k ≤ 1 := by
  have hl : (1:ℝ) ≤ k := by exact_mod_cast hk
  unfold rate
  refine ⟨by positivity,?_,?_⟩
  · rw [div_le_one (by positivity)]
    linarith
  exact le_of_eq (by field_simp)

theorem rate_slots (hk : 0 < k) (h : ℕ) :
    2*(((h:ℝ)+1)+1) ≤ rate k * ((slots h k:ℝ)+1) := by
  unfold rate slots
  push_cast
  field_simp
  linarith

omit [Fintype X] in
theorem Labels.width (H : Labels f a B h) (k : ℕ) :
    ((Fintype.card I+1)^(slots h k+1))^(h+1) ≤ 2^bits h k := by
  have he := H.card
  have h₀ : 0 < 2^h := by positivity
  have h₁ : Fintype.card I+1 ≤ 2^(h+1) := by rw [pow_succ]; omega
  unfold bits
  rw [pow_mul,pow_mul]
  exact Nat.pow_le_pow_left (Nat.pow_le_pow_left h₁ _) _

end LogRank.BlockComm
