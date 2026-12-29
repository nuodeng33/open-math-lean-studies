import QSchur

noncomputable section
open Matrix Equiv
namespace MixedPeriods

def Claim (ι : Type) : Prop :=
  ∀ [Fintype ι] [DecidableEq ι] (A : Grid ι), (∀ i j, Shape (A i j)) → RealPos (flatQ A).det

theorem transport {ι κ : Type} (e : ι ≃ κ) (h : Claim ι) : Claim κ := by
  intro fk dk A ha
  let _ := Fintype.ofEquiv _ e.symm
  let _ := Classical.decEq ι
  rw [← Matrix.det_submatrix_equiv_self (Equiv.prodCongr e (Equiv.refl Two))]
  exact h (fun i j => A (e i) (e j)) (fun i j => ha _ _)

theorem noTile {ι : Type} [Fintype ι] [DecidableEq ι]
    {A : Grid ι} {i : ι} (h : ∀ j, A i j = 0) : det (flatQ A) = 0 := by
  apply Matrix.det_eq_zero_of_row_eq_zero (i,0)
  rintro ⟨j,r⟩
  change A i j 0 r = 0
  rw [h j]
  rfl

theorem oneMore {ι : Type} (ih : Claim ι) : Claim (Option ι) := by
  intro fy dy A h
  let _ := Fintype.ofInjective (@some ι) (Option.some_injective _)
  let _ := Classical.decEq ι
  by_cases z : ∀ j, A none j = 0
  · rw [noTile z]
    exact ⟨0,le_rfl,Complex.ofReal_zero.symm⟩
  push Not at z
  obtain ⟨j,hj⟩ := z
  let s := Equiv.swap none j
  let B := fun i k => A i (s k)
  have hb : ∀ i k, Shape (B i k) := fun _ _ => h _ _
  have hn : B none none ≠ 0 := by simpa [B,s] using hj
  have eq : det (flatQ A) = det (flatQ B) := (permQ A s).symm
  rw [eq]
  have conv := factorQ hb hn
  have eh : det (flatQ B) = det (B none none) * det (flatQ (stepQ B)) := by
    convert! conv using 2
  rw [eh]
  exact rpMul (tilePos (hb _ _)) (ih _ (step_shape hb))

theorem allSizes (ι : Type) [Finite ι] : Claim ι := by
  refine Finite.induction_empty_option (P := Claim) transport ?_ (fun ih => oneMore ih) ι
  intro f d A _
  rw [Matrix.det_isEmpty]
  exact ⟨1,zero_le_one,Complex.ofReal_one.symm⟩

theorem determinant {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Grid ι) (h : ∀ i j, Shape (A i j)) :
    ∃ r : ℝ, 0 ≤ r ∧ (flatQ A).det = (r : ℂ) :=
  allSizes ι A h

end MixedPeriods
