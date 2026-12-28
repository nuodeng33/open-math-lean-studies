module

public import LogRank.JetSplitProduct

/-! Support and evaluation of a product whose input degrees fit the truncation. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Jet

open Finset Matrix Moment
variable {Z : Type} {d : ℕ}

def DegreeLE (p : Key Z d → ℝ) (k : ℕ) : Prop := ∀ w, k < w.val.length → p w = 0

def Fits (p q : Key Z d → ℝ) : Prop :=
  ∀ a b, p a ≠ 0 → q b ≠ 0 → a.val.length + b.val.length ≤ d

variable {k l : ℕ} {p q : Key Z d → ℝ}

theorem DegreeLE.le (hp : DegreeLE p k) (a : Key Z d) (ha : p a ≠ 0) :
    a.val.length ≤ k := le_of_not_gt fun h => ha (hp a h)

theorem DegreeLE.fits (hp : DegreeLE p k) (hq : DegreeLE q l) (h : k+l ≤ d) :
    Fits p q :=
  fun a b ha hb => (Nat.add_le_add (hp.le a ha) (hq.le b hb)).trans h

theorem degreeLE_self (p : Key Z d → ℝ) : DegreeLE p d :=
  fun w h => False.elim (h.not_ge w.property)

theorem degreeLE_one (Z : Type) (d : ℕ) : DegreeLE (one Z d) 0 := by
  intro w hw
  have he : w ≠ empty Z d := by
    intro h
    rw [h] at hw
    exact (Nat.lt_irrefl 0) hw
  simp [one,he]

variable [Fintype Z]

theorem DegreeLE.concat (hp : DegreeLE p k) (hq : DegreeLE q l) :
    DegreeLE (Jet.concat p q) (k+l) := by
  intro w hw
  change (∑ u, merge Z d w u * tens p q u) = 0
  refine sum_eq_zero ?_
  rintro ⟨a,b⟩ _
  by_cases ha : p a = 0
  · simp [tens,ha]
  by_cases hb : q b = 0
  · simp [tens,hb]
  rw [merge_zero w a b ?_,zero_mul]
  intro h
  rw [h,List.length_append] at hw
  exact hw.not_ge (Nat.add_le_add (hp.le a ha) (hq.le b hb))

theorem Fits.eval (h : Fits p q) (z : Z → ℝ) :
    Jet.eval z ⬝ᵥ concat p q = (Jet.eval z ⬝ᵥ p) * (Jet.eval z ⬝ᵥ q) := by
  rw [concat,dotProduct_mulVec,← mulVec_transpose]
  simp only [dotProduct,Fintype.sum_prod_type,Finset.sum_mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  by_cases ha : p a = 0
  · simp [tens,ha]
  by_cases hb : q b = 0
  · simp [tens,hb]
  rw [merge_eval z a b (h a b ha hb)]
  simp only [tens]
  ring

theorem concat_eval (z : Z → ℝ) (hp : DegreeLE p k) (hq : DegreeLE q l) (h : k+l ≤ d) :
    eval z ⬝ᵥ concat p q = (eval z ⬝ᵥ p) * (eval z ⬝ᵥ q) :=
  (hp.fits hq h).eval z

end LogRank.Jet
