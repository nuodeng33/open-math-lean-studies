module

public import FixedXC.Defs
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr

/-! The outer rows constrain all intermediate rows of a signed linear combination. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace FixedXC

variable {r n t k : ℕ} {Q : ℝ} {A : Fin n → Fin r → ℝ}

abbrev Row (r : ℕ) := Fin r → ℝ

def eval (u c : Row r) := ∑ j, u j * c j

def Major (u c : Row r) (p : Fin r) : Prop :=
  ∀ j, u j * |c j| ≤ u p * |c p|

def env (u v : Row r) (p q j : Fin r) : ℝ :=
  (u p / u q) * min (u q / u j) (v q / v j)

def Between (Q : ℝ) (u v w : Row r) : Prop :=
  ∀ q j : Fin r, j ≠ q →
    Q * (min (u q / u j) (v q / v j) * w j) ≤ w q

structure Bands (n t k : ℕ) where
  left : Fin t → Fin n
  right : Fin t → Fin n
  atRow : Fin t → Fin k → Fin n
  unique : ∀ i, Function.Injective (atRow i)
  before : ∀ i l, left i < atRow i l
  after : ∀ i l, atRow i l < right i
  apart : ∀ i j, i < j → right i < left j
  span : ∀ i, left i < right i

namespace Bands

variable (B : Bands n t k)

theorem inj : Function.Injective (fun p : Fin t × Fin k => B.atRow p.1 p.2) := by
  rintro ⟨i,l⟩ ⟨j,m⟩ (h : B.atRow i l = B.atRow j m)
  have ord {a b : Fin t} (ha : a < b) (x y : Fin k) : B.atRow a x < B.atRow b y :=
    (B.after a x).trans ((B.apart a b ha).trans (B.before b y))
  rcases lt_trichotomy i j with hl|rfl|hr
  · exact False.elim ((ord hl l m).ne h)
  · exact Prod.ext rfl (B.unique i h)
  · exact False.elim ((ord hr m l).ne h.symm)

theorem slot {i j a m : ℕ} (hi : i < j) (ha : a < m) :
    i * m + a < j * m := by
  calc
    _ < i*m + m := Nat.add_lt_add_left ha _
    _ = (i+1)*m := (Nat.succ_mul i _).symm
    _ ≤ _ := Nat.mul_le_mul_right m hi

def consecutive (t k : ℕ) : Bands (t * (k + 2)) t k where
  left i := ⟨i.val * (k+2),Nat.mul_lt_mul_of_pos_right i.isLt (by omega)⟩
  right i := ⟨i.val * (k+2) + (k+1),slot i.isLt (by omega)⟩
  atRow i l := ⟨i.val * (k+2) + (l.val+1),slot i.isLt (by omega)⟩
  unique _ _ _ h := by simp only [Fin.mk.injEq] at h; omega
  before _ _ := Fin.mk_lt_mk.mpr (by omega)
  after _ _ := Fin.mk_lt_mk.mpr (by omega)
  apart _ _ h := Fin.mk_lt_mk.mpr (slot (Fin.lt_def.mp h) (by omega))
  span _ := Fin.mk_lt_mk.mpr (by omega)

end Bands
end FixedXC
