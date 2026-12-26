module

public import RankCompetition.NR01.TransferUnit
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Responses of a linear orthogonal involution after the
coordinatewise absolute value is imposed on the first coordinates. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Module
open scoped Classical InnerProductSpace

namespace RankCompetition.NR01.Transfer.Feedback

variable {r : ℕ}

abbrev Space (r : ℕ) := EuclideanSpace ℝ (Fin r ⊕ Fin 3)

def pack (z : Fin r → ℝ) (m u v : ℝ) : Space r :=
  WithLp.toLp 2 (Sum.elim z ![m,u,v])

@[simp] lemma pack_inl (z : Fin r → ℝ) (m u v : ℝ) (i : Fin r) :
    pack z m u v (.inl i) = z i := rfl

@[simp] lemma pack_inr (z : Fin r → ℝ) (m u v : ℝ) (i : Fin 3) :
    pack z m u v (.inr i) = ![m,u,v] i := rfl

lemma pack_sum (z w : Fin r → ℝ) (m u v h a b : ℝ) :
    pack z m u v + pack w h a b = pack (z+w) (m+h) (u+a) (v+b) := by
  ext i
  cases i with
  | inl => rfl
  | inr i => fin_cases i <;> rfl

lemma pack_sub (z w : Fin r → ℝ) (m u v h a b : ℝ) :
    pack z m u v - pack w h a b = pack (z-w) (m-h) (u-a) (v-b) := by
  ext i
  cases i with
  | inl => rfl
  | inr i => fin_cases i <;> rfl

lemma pack_scale (z : Fin r → ℝ) (m u v t : ℝ) :
    t • pack z m u v = pack (t • z) (t*m) (t*u) (t*v) := by
  ext i
  cases i with
  | inl => rfl
  | inr i => fin_cases i <;> rfl

lemma pack_inner (z w : Fin r → ℝ) (m u v h a b : ℝ) :
    ⟪pack z m u v,pack w h a b⟫_ℝ =
      (∑ i, z i * w i) + m*h + u*a + v*b := by
  simp [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fintype.sum_sum_type,Fin.sum_univ_succ,mul_comm]
  ring

structure Mirror (r : ℕ) where
  map : Space r ≃ₗᵢ[ℝ] Space r
  twice : Function.Involutive map

def Responds (R : Mirror r) (z : Fin r → ℝ) (m h u v : ℝ) :=
  R.map (pack z m 0 0) = pack (fun i => |z i|) h u v

def Out (R : Mirror r) (m h u v : ℝ) := ∃ z, Responds R z m h u v

variable {R : Mirror r} {z w : Fin r → ℝ} {m n h g u v a b : ℝ}

lemma Responds.radius (h₁ : Responds R z m h u v) : h^2 + u^2 + v^2 = m^2 := by
  have he := R.map.inner_map_map (pack z m 0 0) (pack z m 0 0)
  rw [h₁,pack_inner,pack_inner] at he
  have hh (i : Fin r) : |z i| * |z i| = z i * z i := by rw [← sq,sq_abs,sq]
  simp_rw [hh] at he
  linarith

lemma Responds.cross (h₁ : Responds R z m h u v) (h₂ : Responds R w n g a b) :
    ∑ i, (|z i| + z i) * (|w i| - w i) =
      (m+h)*(n-g) - u*a - v*b := by
  have he := R.map.inner_map_map (pack z m 0 0) (pack w n 0 0)
  have hf := R.map.inner_map_map (pack z m 0 0) (R.map (pack w n 0 0))
  rw [h₁,h₂,pack_inner,pack_inner] at he
  rw [R.twice,h₁,h₂,pack_inner,pack_inner] at hf
  simp only [add_mul,mul_sub,sum_add_distrib,sum_sub_distrib]
  linarith

lemma Out.bound (h₁ : Out R m h u v) (h₂ : Out R n g a b) :
    u*a + v*b ≤ (m+h)*(n-g) := by
  obtain ⟨z,hz⟩ := h₁
  obtain ⟨w,hw⟩ := h₂
  have hh : 0 ≤ ∑ i, (|z i| + z i) * (|w i| - w i) :=
    sum_nonneg fun i _ => mul_nonneg (by linarith [neg_le_abs (z i)])
      (sub_nonneg.mpr (le_abs_self _))
  rw [hz.cross hw] at hh
  linarith

end RankCompetition.NR01.Transfer.Feedback
