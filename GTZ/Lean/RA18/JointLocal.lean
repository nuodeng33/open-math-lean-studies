module

public import RA18.JointFrame
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Tactic.FunProp

/-! The same ensemble is isotropic globally and has each row as
an eigenvector after restricting to contacts that contain its label. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight
open Matrix Finset
variable {ι : Type} [Fintype ι] {r s n : ℕ}
    {A : Matrix ι (Fin r) ℝ} {B : Matrix ι (Fin s) ℝ} {w : ι → ℝ}

open Filter Topology
open scoped Classical
namespace Joint

variable {z : ↥(tightSets A w) → Fin r → ℝ} {p : ↥(tightSets A w) → ℝ}

theorem Certificate.direction (hp : Certificate A w z p) (i : ι) (h : Fin r → ℝ) :
    ∑ S, p S * select S.val w i * (A i ⬝ᵥ z S) * (h ⬝ᵥ z S) = 0 := by
  have hf (j : Fin r) : ∑ S, h j * (p S * (select S.val w i * (A *ᵥ z S) i * z S j)) = 0 := by
    rw [← mul_sum,hp.balance,mul_zero]
  have he := sum_eq_zero (s:=univ) (fun j _ => hf j)
  rw [sum_comm] at he
  refine Eq.trans ?_ he
  exact sum_congr rfl fun S _ => by
    rw [show h ⬝ᵥ z S = ∑ j, h j * z S j by rfl,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    change p S * select S.val w i * (A i ⬝ᵥ z S) * (h j * z S j) =
      h j * (p S * (select S.val w i * (A i ⬝ᵥ z S) * z S j))
    ring

theorem Certificate.by_label (hp : Certificate A w z p) (hi : LinearIndependent ℝ (moment A))
    (hn : Fintype.card ι = r*(r+1)/2) (hu : ∀ i, sq (A i) = 1)
    (i : ι) (h : Fin r → ℝ) :
    (∑ S, if i ∈ S.val then p S * (A i ⬝ᵥ z S) * (h ⬝ᵥ z S) else 0) =
      w i * (A i ⬝ᵥ h) := by
  rw [← hp.linear hi hn hu (A i) h,mul_sum,← sub_eq_zero,← sum_sub_distrib]
  refine Eq.trans ?_ (hp.direction i h)
  refine sum_congr rfl fun S _ => ?_
  unfold select
  by_cases he : i ∈ S.val <;> simp only [he,↓reduceIte] <;> ring

theorem Certificate.price_total (hp : Certificate A w z p) (hi : LinearIndependent ℝ (moment A))
    (hn : Fintype.card ι = r*(r+1)/2) (hu : ∀ i, sq (A i) = 1) :
    ∑ S, p S * sq (z S) = r := by
  have hx (j : Fin r) : ∑ S, p S * (z S j)^2 = 1 := by
    have h := hp.parseval hi hn hu (Pi.single j 1)
    rw [sq_dot] at h
    simpa using h
  simp only [sq,mul_sum]
  rw [sum_comm]
  simp only [hx]
  simp

end Joint
end RA18.Weight
