import LinePivot

noncomputable section
open Matrix
namespace LineCost

def Claim (ι : Type) : Prop :=
  ∀ [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ), M.PosDef →
    (∀ i, M i i ≤ 5) → M.det ≤ 5 ^ Fintype.card ι

theorem transport {ι κ : Type} (e : ι ≃ κ) (h : Claim ι) : Claim κ := by
  intro fk dk A ha hd
  let _ := Fintype.ofEquiv _ e.symm
  let _ := Classical.decEq ι
  rw [← Matrix.det_submatrix_equiv_self e, ← Fintype.card_congr e]
  exact h _ (ha.submatrix e.injective) (fun _ => hd _)

variable {ι : Type}

def cut : (Unit ⊕ ι) ≃ Option ι where
  toFun
    | .inl _ => none
    | .inr i => some i
  invFun
    | none => .inl ()
    | some i => .inr i
  left_inv := by rintro (_|i) <;> rfl
  right_inv := by rintro (_|i) <;> rfl

theorem oneMore (ih : Claim ι) : Claim (Option ι) := by
  intro fy dy M h hd
  let _ := Fintype.ofInjective (@some ι) (Option.some_injective _)
  let _ := Classical.decEq ι
  let A : Matrix Unit Unit ℝ := Matrix.of fun _ _ => M none none
  let B : Matrix Unit ι ℝ := Matrix.of fun _ j => M none (some j)
  let D := M.submatrix some some
  have hc : M.submatrix cut cut = fromBlocks A B Bᴴ D := by
    ext i j
    cases i <;> cases j <;> try rfl
    exact (h.1.apply _ _).symm
  have hp := h.submatrix cut.injective
  rw [hc] at hp
  obtain ⟨hs,hle,he⟩ := dropFirst hp
  have ht := ih _ hs (fun i => (hle i).trans (hd _))
  have e : Fintype.card (Option ι) = Fintype.card ι + 1 := by
    convert! Fintype.card_option (α := ι) using 2
  rw [← Matrix.det_submatrix_equiv_self cut,hc,he,e,pow_succ',mul_comm]
  rw [mul_comm 5]
  exact mul_le_mul ht (hd none) h.diag_pos.le (by positivity)

theorem allSizes (ι : Type) [Finite ι] : Claim ι := by
  refine Finite.induction_empty_option (P := Claim) transport ?_ (fun ih => oneMore ih) ι
  intro f d A _ _
  simp

theorem bound {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (h : M.PosDef) (hd : ∀ i, M i i ≤ 5) :
    |M.det| ≤ 5 ^ Fintype.card ι := by
  rw [abs_of_pos h.det_pos]
  exact allSizes ι M h hd

end LineCost
