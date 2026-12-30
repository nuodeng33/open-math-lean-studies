import KSFullMeasureClass

namespace KSTorus
open KSClifford Finset
open scoped Matrix
noncomputable section
variable {N : Type*} [Fintype N] [DecidableEq N]

theorem circleAction (a : ℤ) (h : ∀ x : Circle, a • x = 0) : a = 0 := by
  by_contra e
  have k : (a:ℝ) ≠ 0 := by exact_mod_cast e
  have z : (↑(a • ((1/2:ℝ)/a)) : Circle) = 0 := by rw [AddCircle.coe_zsmul]; exact h _
  rw [zsmul_eq_mul,mul_div_cancel₀ _ k,AddCircle.coe_eq_zero_iff] at z
  obtain ⟨m,hm⟩ := z
  rw [zsmul_eq_mul,mul_one,eq_div_iff (by norm_num : (2:ℝ) ≠ 0)] at hm
  have r : m * 2 = (1:ℤ) := by exact_mod_cast hm
  omega

theorem integerMapInjective {Z W : Mat ℤ N} (h : ∀ x, induce Z x = induce W x) : Z = W := by
  ext i j
  apply sub_eq_zero.mp
  apply circleAction
  intro x
  let v : T N := fun t => if t=i then x else 0
  have e := congrFun (h v) j
  simp [induce,v,smul_ite] at e
  rw [sub_smul,e,sub_self]

theorem reverseProduct {Z W : Mat ℤ N} {n : ℕ}
    (e : ∀ x, induce Z (induce W x) = n • x) :
    R (Q W) * R (Q Z) = (n:ℝ) • (1:Mat ℝ N) := by
  have z : W * Z = (n:ℤ) • (1:Mat ℤ N) :=
    integerMapInjective (fun x => by rw [←compose,e,scalarId])
  unfold R Q
  rw [←map_mul,←map_mul,z,map_zsmul,map_zsmul,map_one,map_one]
  rw [←Int.cast_smul_eq_zsmul ℝ,Int.cast_natCast]

theorem inverseScale {A B : Mat ℝ N} {q : Tensor ℝ N} {s t : ℝ}
    (a : scales A s q) (e : B*A = t • (1:Mat ℝ N)) (hs : s ≠ 0) :
    scales B (t^4/s) q := by
  have h : scales (1:Mat ℝ N) 1 q := by
    intro u v w x
    simp
  have k := scaleWeight h t
  intro u v w x
  have z := a (Bᵀ *ᵥ u) (Bᵀ *ᵥ v) (Bᵀ *ᵥ w) (Bᵀ *ᵥ x)
  simp only [Matrix.mulVec_mulVec,←Matrix.transpose_mul,e] at z
  rw [k,mul_one] at z
  rw [div_mul_eq_mul_div,eq_div_iff hs,mul_comm]
  exact z.symm

end
end KSTorus
