module

public import LogRank.CrossPreparation

/-! Ordered words through a fixed degree, including the empty word. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Jet

open Finset Matrix Moment
variable {Z : Type} {d : ℕ}

abbrev Key (Z : Type) (d : ℕ) := {l : List Z // l.length ≤ d}

def ofWord (u : Angle.words Z (d+1)) : Key Z d :=
  ⟨List.ofFn u.2, by rw [List.length_ofFn]; exact Nat.le_of_lt_succ u.1.isLt⟩

theorem ofWord_surjective (Z : Type) (d : ℕ) :
    Function.Surjective (ofWord (Z := Z) (d := d)) := by
  rintro ⟨l,h⟩
  refine ⟨⟨⟨l.length,Nat.lt_succ_of_le h⟩,l.get⟩,Subtype.ext ?_⟩
  exact List.ofFn_get _

open scoped Classical in
instance keyFintype (Z : Type) [Fintype Z] (d : ℕ) : Fintype (Key Z d) :=
  Fintype.ofSurjective ofWord (ofWord_surjective Z d)

def empty (Z : Type) (d : ℕ) : Key Z d := ⟨[],Nat.zero_le _⟩

def append (a b : Key Z d) (h : a.val.length + b.val.length ≤ d) : Key Z d :=
  ⟨a.val ++ b.val, by rw [List.length_append]; exact h⟩

def eval (z : Z → ℝ) (w : Key Z d) : ℝ := (w.val.map z).prod

theorem eval_empty (z : Z → ℝ) (d : ℕ) : eval z (empty Z d) = 1 := rfl

theorem eval_append (z : Z → ℝ) (a b : Key Z d) (h : a.val.length + b.val.length ≤ d) :
    eval z (append a b h) = eval z a * eval z b := by
  simp only [eval,append,List.map_append,List.prod_append]

theorem key_count (Z : Type) [Fintype Z] (d : ℕ) :
    Fintype.card (Key Z d) ≤ (d+1) * (max 1 (Fintype.card Z)) ^ d := by
  apply (Fintype.card_le_of_surjective _ (ofWord_surjective Z d)).trans
  rw [Fintype.card_sigma]
  have h (k : Fin (d+1)) : Fintype.card (Fin k.val → Z) ≤
      (max 1 (Fintype.card Z)) ^ d := by
    rw [Fintype.card_fun,Fintype.card_fin]
    exact (Nat.pow_le_pow_left (le_max_right _ _) _).trans
      (Nat.pow_le_pow_right (by omega) (Nat.le_of_lt_succ k.isLt))
  exact (sum_le_sum (s := univ) fun k _ => h k).trans_eq (by
    rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul])

end LogRank.Jet
