import JetWords.Ops
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

namespace JetWords
noncomputable section

variable {m : Layout} {ι : Type*} [Fintype ι]

def UnitBox {α : Type*} (v : α → ℝ) : Prop := ∀ i, |v i| ≤ 1

def features (v : X m → ℝ) (u : Fin m.k → ℝ) : Y m → ℝ
  | .inl (i,j) => v i * v j
  | .inr i => u i

def dot (a : ι → ℤ) (v : ι → ℝ) : ℝ := ∑ i, (a i : ℝ) * v i

def Jet.value (x : Jet m) (v : X m → ℝ) (u : Fin m.k → ℝ) : ℝ :=
  (x.c : ℝ) + dot x.a v + dot x.q (features v u)

def Jet.Before (x : Jet m) (p : ℕ) : Prop :=
  ∀ j : Fin m.k, p ≤ j.val → x.q (.inr j) = 0

theorem features_unit {v : X m → ℝ} {u : Fin m.k → ℝ} (hv : UnitBox v) (hu : UnitBox u) :
    UnitBox (features v u) := by
  rintro (⟨i,j⟩|k)
  · simp only [features,abs_mul]
    exact (mul_le_mul_of_nonneg_right (hv i) (abs_nonneg _)).trans (by simpa using hv j)
  · exact hu k

theorem dot_bound {v : ι → ℝ} (hv : UnitBox v) (a : ι → ℤ) : |dot a v| ≤ (mass a : ℝ) := by
  unfold dot mass
  push_cast
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hv i)

theorem dot_entry_add (a b : ι → ℤ) (v : ι → ℝ) :
    dot (fun i => a i + b i) v = dot a v + dot b v := by
  simp [dot,add_mul,Finset.sum_add_distrib]

theorem dot_entry_sub (a b : ι → ℤ) (v : ι → ℝ) :
    dot (fun i => a i - b i) v = dot a v - dot b v := by
  simp [dot,sub_mul,Finset.sum_sub_distrib]

theorem dot_entry_scale (z : ℤ) (a : ι → ℤ) (v : ι → ℝ) :
    dot (fun i => z*a i) v = (z:ℝ)*dot a v := by
  simp [dot,mul_assoc,Finset.mul_sum]

theorem dot_outer (x y : X m → ℤ) (v : X m → ℝ) (u : Fin m.k → ℝ) :
    dot (outer x y) (features v u) = dot x v * dot y v := by
  unfold dot
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.sum_mul]
  simp only [outer, features, Int.cast_mul, Int.cast_zero, zero_mul, Finset.sum_const_zero,
    add_zero, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem dot_noise (i : Fin m.k) (z : ℤ) (v : X m → ℝ) (u : Fin m.k → ℝ) :
    dot (noise (m:=m) i z) (features v u) = (z:ℝ)*u i := by
  simp [dot,noise,ite_mul,features]

theorem value_plus (x y : Jet m) (v : X m → ℝ) (u : Fin m.k → ℝ) :
    (addJet x y).value v u = x.value v u + y.value v u := by
  simp only [Jet.value,addJet,dot_entry_add,Int.cast_add]
  ring

theorem value_minus (x y : Jet m) (v : X m → ℝ) (u : Fin m.k → ℝ) :
    (subJet x y).value v u = x.value v u - y.value v u := by
  simp only [Jet.value,subJet,dot_entry_sub,Int.cast_sub]
  ring

theorem dot_agree (q : Y m → ℤ) (v : X m → ℝ)
    (u u' : Fin m.k → ℝ) {p : ℕ}
    (hq : ∀ j : Fin m.k, p ≤ j.val → q (.inr j) = 0)
    (hu : ∀ j : Fin m.k, j.val < p → u' j = u j) :
    dot q (features v u') = dot q (features v u) := by
  apply Finset.sum_congr rfl
  rintro (s|j) _
  · rfl
  · rcases lt_or_ge j.val p with h|h
    · simp only [features,hu j h]
    · simp only [hq j h,Int.cast_zero,zero_mul]

theorem Jet.Before.value_eq {x : Jet m} {p : ℕ} (hx : x.Before p)
    (v : X m → ℝ) {u u' : Fin m.k → ℝ} (hu : ∀ j, j.val < p → u' j = u j) :
    x.value v u' = x.value v u := by
  rw [Jet.value, Jet.value, dot_agree x.q v u u' hx hu]

end
end JetWords
