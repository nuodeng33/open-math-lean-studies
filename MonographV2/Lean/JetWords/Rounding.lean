import JetWords.RealModel
import Mathlib.Algebra.BigOperators.Field
set_option maxHeartbeats 260000
namespace JetWords
noncomputable section
variable {ι : Type*} [Fintype ι] {m : Layout}

theorem scale_pos : 0 < (scale : ℝ) := by
  exact_mod_cast (by decide : 0 < scale)

theorem floor_err (z d : ℤ) (hd : 0 < d) :
    |(z:ℝ)/d - ((z/d:ℤ):ℝ)| ≤ 1 := by
  have h : (0:ℝ) < d := by exact_mod_cast hd
  have h₁ : (z/d)*d ≤ z := (Int.le_ediv_iff_mul_le hd).mp le_rfl
  have h₂ : z < (z/d+1)*d := (Int.ediv_lt_iff_lt_mul hd).mp (by omega)
  have lo : ((z/d:ℤ):ℝ) ≤ (z:ℝ)/d :=
    (le_div_iff₀ h).mpr (by exact_mod_cast h₁)
  have hi : (z:ℝ)/d < ((z/d:ℤ):ℝ)+1 :=
    (div_lt_iff₀ h).mpr (by exact_mod_cast h₂)
  rw [abs_of_nonneg (sub_nonneg.mpr lo)]
  linarith

theorem dot_floor_err (x : ι → ℤ) {v : ι → ℝ} (hv : UnitBox v) (d : ℤ) (hd : 0 < d) :
    |dot x v / d - dot (fun i => x i / d) v| ≤ (Fintype.card ι : ℝ) := by
  rw [dot, dot, Finset.sum_div, ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ : ι, (1:ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      rw [mul_div_right_comm, ← sub_mul, abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hv i)).trans (floor_err _ _ hd)
    _ = _ := by simp

def clipped (x y : Jet m) : Jet m :=
  ⟨x.c*y.c/scale,fun i => first x y i / scale,
    fun i => second x y i / 2^(precision+1)⟩

theorem dot_first (x y : Jet m) (v : X m → ℝ) :
    dot (first x y) v = y.c * dot x.a v + x.c * dot y.a v := by
  unfold first
  rw [dot_entry_add, dot_entry_scale, dot_entry_scale]

theorem dot_second (x y : Jet m) (v : X m → ℝ) (u : Fin m.k → ℝ) :
    dot (second x y) (features v u) =
      2*((y.c:ℝ)*dot x.q (features v u) + x.c*dot y.q (features v u)) +
       dot y.a v*dot x.a v + dot x.a v*dot y.a v := by
  unfold second
  rw [dot_entry_add, dot_entry_add, dot_entry_scale, dot_entry_add, dot_entry_scale,
    dot_entry_scale, dot_outer, dot_outer, Int.cast_ofNat]

def truncation (x y : Jet m) (v : X m → ℝ) (u : Fin m.k → ℝ) : ℝ :=
  (x.c:ℝ)*y.c/scale +
    dot (first x y) v / scale +
    dot (second x y) (features v u) / (2^(precision+1):ℝ)

theorem clip_err (x y : Jet m) {v : X m → ℝ} {u : Fin m.k → ℝ}
    (hv : UnitBox v) (hu : UnitBox u) :
    |truncation x y v u - (clipped x y).value v u| ≤ 1 + (m.n:ℝ) + m.size := by
  have he := floor_err (x.c*y.c) scale (by decide)
  rw [Int.cast_mul] at he
  have ha := dot_floor_err (first x y) hv scale (by decide)
  have hq := dot_floor_err (second x y) (features_unit hv hu) (2^(precision+1)) (by decide)
  rw [cardY, Int.cast_pow,Int.cast_ofNat] at hq
  rw [Fintype.card_fin] at ha
  unfold truncation
  dsimp only [clipped,Jet.value]
  rw [add_sub_add_comm,add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add he ha)) hq)

theorem product_split (x y : Jet m) (v : X m → ℝ) (u : Fin m.k → ℝ) :
    x.value v u * y.value v u / (scale : ℝ) - truncation x y v u =
    (dot x.a v * dot y.q (features v u) + dot y.a v * dot x.q (features v u) +
      dot x.q (features v u) * dot y.q (features v u)) / (scale : ℝ) := by
  have hd : (2 : ℝ)^(precision + 1) = (scale:ℝ)*2 := by
    simp [scale,pow_succ]
  rw [Jet.value, Jet.value, truncation, hd, dot_first, dot_second]
  have h := scale_pos.ne'
  field_simp
  ring

private theorem abs_three (a b r s A B R S : ℝ)
    (ha : |a| ≤ A) (hb : |b| ≤ B) (hr : |r| ≤ R) (hs : |s| ≤ S) :
    |a*s + b*r + r*s| ≤ A*S+B*R+R*S := by
  have h₁ : |a*s| ≤ A*S := by
    rw [abs_mul]
    exact mul_le_mul ha hs (abs_nonneg _) ((abs_nonneg a).trans ha)
  have h₂ : |b*r| ≤ B*R := by
    rw [abs_mul]
    exact mul_le_mul hb hr (abs_nonneg _) ((abs_nonneg b).trans hb)
  have h₃ : |r*s| ≤ R*S := by
    rw [abs_mul]
    exact mul_le_mul hr hs (abs_nonneg _) ((abs_nonneg r).trans hr)
  have h₄ := (abs_add_le (a*s) (b*r)).trans (add_le_add h₁ h₂)
  exact (abs_add_le (a*s+b*r) (r*s)).trans (add_le_add h₄ h₃)

attribute [local irreducible] dot mass
theorem tail_error (x y : Jet m) {v : X m → ℝ} {u : Fin m.k → ℝ}
    (hv : UnitBox v) (hu : UnitBox u) :
    |x.value v u * y.value v u / (scale:ℝ) - truncation x y v u| ≤
      (excess x y : ℝ) / scale := by
  have h := features_unit hv hu
  have t := abs_three _ _ _ _ _ _ _ _ (dot_bound hv x.a) (dot_bound hv y.a)
    (dot_bound h x.q) (dot_bound h y.q)
  rw [product_split, abs_div, abs_of_pos scale_pos]
  simp only [excess, Int.cast_add, Int.cast_mul]
  exact div_le_div_of_nonneg_right t scale_pos.le

theorem rounding_and_tail (x y : Jet m) {v : X m → ℝ} {u : Fin m.k → ℝ}
    (hv : UnitBox v) (hu : UnitBox u) :
    |x.value v u * y.value v u / (scale:ℝ) - (clipped x y).value v u| ≤
      (budget x y:ℝ) := by
  have hr := (abs_le.mp (floor_err (excess x y) scale (by decide))).2
  apply (abs_sub_le _ (truncation x y v u) _).trans
  apply (add_le_add (tail_error x y hv hu) (clip_err x y hv hu)).trans
  unfold budget
  push_cast
  linarith

#print axioms rounding_and_tail
end
end JetWords
