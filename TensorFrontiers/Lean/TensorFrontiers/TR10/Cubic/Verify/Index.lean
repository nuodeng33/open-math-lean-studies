module

public import TensorFrontiers.TR10.Cubic.Normalize.Tetra
public import TensorFrontiers.TR10.Cubic.Upper.Cofactors
public import TensorFrontiers.TR10.Cubic.Upper.Check.Core

/-! Support tests on a labelled tetrahedron and strict sorting of finite tables. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped Classical

namespace TensorFrontiers.TR10.Cubic.Verify


open Normalize
open Upper.Check (θ)

variable {n m : ℕ} {F : Fin m → Fin 4 → Fin n}
  {p : Fin m → Fin n → ℂ} {c : Fin m → ℂ}

/-- A packed characteristic vector for a set of vertices. -/
def bit (i : Fin n) : ℕ := 1 <<< i.val

theorem test (i : Fin n) (k : ℕ) : (bit i).testBit k = decide (i.val = k) := by
  simp [bit, Nat.shiftLeft_eq, Nat.testBit_two_pow]

def mask (T : Fin 4 → Fin n) : ℕ :=
  bit (T 0) ||| bit (T 1) ||| bit (T 2) ||| bit (T 3)

def separate4 (T : Fin 4 → Fin n) : Bool :=
  T 0 != T 1 && T 0 != T 2 && T 0 != T 3 &&
  T 1 != T 2 && T 1 != T 3 && T 2 != T 3

theorem separate4_sound {T : Fin 4 → Fin n} (h : separate4 T) :
    Function.Injective T := by
  simp only [separate4, Bool.and_eq_true, bne_iff_ne] at h
  intro a b he
  fin_cases a <;> fin_cases b <;> simp at he ⊢ <;> tauto

theorem point (T : Fin 4 → Fin n) (k : ℕ) :
    (mask T).testBit k ↔ ∃ i : Fin 4, (T i).val = k := by
  simp [mask, Nat.testBit_or, test, Fin.exists_fin_succ, or_assoc]

/-- Successive strict comparisons suffice for injectivity. -/
def step {s : ℕ} (key : Fin s → ℕ) (i : Fin s) : Bool :=
  if h : i.val+1 < s then Nat.blt (key i) (key ⟨i.val+1,h⟩) else true

theorem step_injective {s : ℕ} {key : Fin s → ℕ} (h : ∀ i, step key i) :
    Function.Injective key := by
  cases s
  · exact fun i => Fin.elim0 i
  apply StrictMono.injective
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  have he := h i.castSucc
  simp [step, Nat.succ_lt_succ i.isLt] at he
  exact he

def distinct (F : Fin m → Fin 4 → Fin n) (u : Fin m) : Bool :=
  separate4 (F u) && step (fun t => mask (F t)) u

theorem present (H : Upper.Circuits θ F p c) (t : Fin m) (i : Fin n) :
    p t i ≠ 0 ↔ ∃ j, F t j = i := by
  constructor
  · exact fun h => by_contra fun he => h (H.zero t i he)
  rintro ⟨j,rfl⟩
  exact H.incidence _ _

theorem four (H : Upper.Circuits θ F p c) (t : Fin m) :
    (supp (p t)).card = 4 := by
  have h : supp (p t) = univ.image (F t) := by
    ext i
    simp [present H]
  rw [h, Finset.card_image_of_injective _ (H.distinct t), Finset.card_univ, Fintype.card_fin]

theorem different (H : Upper.Circuits θ F p c) (hd : ∀ u, distinct F u) :
    Function.Injective (fun t => supp (p t)) := by
  intro t s h
  apply step_injective (key := fun u => mask (F u))
    (fun u => (Bool.and_eq_true _ _ |>.mp (hd u)).2)
  apply Nat.eq_of_testBit_eq
  intro k
  have hm (u : Fin m) : (mask (F u)).testBit k ↔ ∃ v ∈ supp (p u), v.val = k := by
    rw [point]
    constructor
    · exact fun ⟨j,hj⟩ => ⟨_,in_supp.mpr (H.incidence u j),hj⟩
    rintro ⟨v,hv,rfl⟩
    obtain ⟨j,rfl⟩ := (present H _ _).mp (in_supp.mp hv)
    exact ⟨j,rfl⟩
  change supp (p t) = supp (p s) at h
  exact Bool.eq_iff_iff.mpr (by rw [hm,hm,h])

end TensorFrontiers.TR10.Cubic.Verify
