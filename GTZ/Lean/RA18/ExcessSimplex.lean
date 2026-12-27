module

public import RA18.ExcessNear
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-! A threshold example with a repeated simplex direction. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Excess
open Matrix Finset Filter Topology Universal
open scoped Classical
variable {ι : Type} [Fintype ι] {r : ℕ}
    {A : Matrix ι (Fin r) ℝ} {w : ι → ℝ}


namespace Simplex

variable {s : ℕ}

def rows (r s : ℕ) : Frame (r+s) r :=
  of (Fin.append (fun i => Pi.single i (1:ℝ) : Fin r → Fin r → ℝ)
    (fun _ : Fin s => (1 : Fin r → ℝ)))

def mass (r s : ℕ) : Fin (r+s) → ℝ :=
  Fin.append (fun _ : Fin r => 1 / ((r:ℝ)+1))
    (fun _ : Fin s => 1 / (((r:ℝ)+1)*s))

def label (r s : ℕ) : Fin (r+s) → Option (Fin r) :=
  Fin.append some (fun _ : Fin s => none)

theorem positive (hs : 1 ≤ s) (i : Fin (r+s)) : 0 < mass r s i := by
  have h : 0 < (s:ℝ) := by exact_mod_cast (show 0 < s by omega)
  cases i using Fin.addCases <;> simp only [mass,Fin.append_left,Fin.append_right] <;> positivity

theorem total (r : ℕ) (hs : 1 ≤ s) : ∑ i, mass r s i = 1 := by
  have h : 0 < (s:ℝ) := by exact_mod_cast (show 0 < s by omega)
  rw [Fin.sum_univ_add]
  simp only [mass,Fin.append_left,Fin.append_right,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

theorem first (s : ℕ) (x : Fin r → ℝ) (i : Fin r) :
    (rows r s *ᵥ x) (Fin.castAdd s i) = x i := by
  simp [rows,mulVec,Fin.append_left]

theorem last (x : Fin r → ℝ) (i : Fin s) :
    (rows r s *ᵥ x) (Fin.natAdd r i) = ∑ j, x j := by
  simp [rows,mulVec,dotProduct,Fin.append_right]

theorem full (r s : ℕ) : Function.Injective (rows r s).mulVec := by
  intro x y h
  exact funext fun i => (first s x i).symm.trans ((congrFun h _).trans (first s y i))

theorem formula (hs : 1 ≤ s) (x : Fin r → ℝ) :
    cost (rows r s) (mass r s) x = (sq x + (∑ i, x i)^2) / ((r:ℝ)+1) := by
  have h : 0 < (s:ℝ) := by exact_mod_cast (show 0 < s by omega)
  rw [cost,Fin.sum_univ_add]
  simp only [mass,Fin.append_left,Fin.append_right,first,last,← mul_sum,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,sq]
  field_simp

theorem direction (hs : 1 ≤ s) (j : Option (Fin r)) :
    ∃ x, cost (rows r s) (mass r s) x = (r : ℝ) ∧
      ∀ k, label r s k ≠ j → ((rows r s *ᵥ x) k)^2 = 1 := by
  cases j with
  | none =>
    refine ⟨1,?_,?_⟩
    · rw [formula hs,div_eq_iff (by positivity)]
      simp [sq]
      ring
    · intro k
      cases k using Fin.addCases
      · simp [first]
      simp [label]
  | some i =>
    let x := fun k : Fin r => 1 - (if k = i then ((r:ℝ)+1) else 0)
    have hsum : (∑ k, x k) = -1 := by
      simp [x,sum_sub_distrib]
    have he : sq x = r + ((r:ℝ)^2 - 1) := by
      have hh (k) : x k ^ 2 = (1:ℝ) + if k = i then (r:ℝ)^2 - 1 else 0 := by
        unfold x
        split <;> ring
      simp only [sq,hh,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
        mul_one,sum_ite_eq',mem_univ,↓reduceIte]
    refine ⟨x,?_,?_⟩
    · rw [formula hs,div_eq_iff (by positivity),hsum,he];ring
    · intro k
      cases k using Fin.addCases
      · intro hk
        rw [first]
        simp [label] at hk
        simp [x,hk]
      intro _
      rw [last,hsum]
      norm_num

theorem loss_all (hr : 1 ≤ r) (hs : 1 ≤ s) :
    Obstructed (rows r s) (mass r s) := by
  intro I hc
  have hl : (I.image (label r s)).card < (univ : Finset (Option (Fin r))).card := by
    rw [card_univ,Fintype.card_option,Fintype.card_fin]
    exact lt_of_le_of_lt card_image_le (by omega)
  obtain ⟨j,_,hj⟩ := exists_mem_notMem_of_card_lt_card hl
  obtain ⟨x,hx,he⟩ := direction hs j
  have hv (k) (hk : k ∈ I) : ((rows r s *ᵥ x) k)^2 = 1 :=
    he k (fun h => hj (h ▸ mem_image_of_mem (label r s) hk))
  refine ⟨x,?_,?_⟩
  · intro h
    have hr' : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
    exact hr'.ne (by simpa [h,cost] using hx)
  · rw [gap,hx,sum_congr rfl hv,sum_const,hc,nsmul_eq_mul,mul_one,sub_self]

end Simplex

end RA18.Weight.Excess
