import KSFullVolume

namespace KSClifford.System
open KSVolume Finset
noncomputable section
variable {I N : Type*} [Fintype N] [DecidableEq N] [Fintype I] [DecidableEq I]
variable (F : System ℝ I N)

omit [DecidableEq I] in
theorem vecAdd (x y : I → ℝ) : F.vec (x+y) = F.vec x + F.vec y := by
  simp only [vec,Pi.add_apply,add_smul,sum_add_distrib]

omit [DecidableEq I] in
theorem rowsToClifford {a b c x y z : I → ℝ} {M : Matrix (Fin 3) (Fin 3) ℝ}
    (h : bundleRows x y z = M * bundleRows a b c) :
    F.vec x = blend (M 0) (F.vec a) (F.vec b) (F.vec c) ∧
    F.vec y = blend (M 1) (F.vec a) (F.vec b) (F.vec c) ∧
    F.vec z = blend (M 2) (F.vec a) (F.vec b) (F.vec c) := by
  have e (i : Fin 3) : F.vec (bundleRows x y z i) = blend (M i) (F.vec a) (F.vec b) (F.vec c) := by
    have k : bundleRows x y z i = M i 0 • a + M i 1 • b + M i 2 • c := by
      rw [h]
      funext j
      simp [Matrix.mul_apply,Fin.sum_univ_three,bundleRows]
    rw [k,F.vecAdd,F.vecAdd,F.vecScale,F.vecScale,F.vecScale,blend]
  exact ⟨e 0,e 1,e 2⟩

theorem triad {x y z : I → ℝ} (h : F.frame x y z) :
    wedge (F.vec x) (F.vec y) (F.vec z) =
      (6:ℝ) • (F.vec z * F.rotation x y) := by
  rw [←cycle]
  exact KSVolume.anti (F.swap ((F.dot_swap z x).trans h.2.2.1))
      (F.swap ((F.dot_swap z y).trans h.2.2.2)) (F.swap h.1.2.2) |>.trans
    (by rw [Matrix.mul_assoc]; rfl)

theorem triadSquared {x y z : I → ℝ} (h : F.frame x y z) :
    (F.vec z * F.rotation x y) * (F.vec z * F.rotation x y) = -1 := by
  have c : F.vec z * F.rotation x y = F.rotation x y * F.vec z := by
    rw [rotation,←Matrix.mul_assoc,F.swap h.2.2.1,neg_mul,Matrix.mul_assoc,F.swap h.2.2.2,
      mul_neg,neg_neg,Matrix.mul_assoc]
  rw [Matrix.mul_assoc,←Matrix.mul_assoc (F.rotation x y),←c,Matrix.mul_assoc,
    F.complex _ _ h.1.1 h.1.2.1 h.1.2.2,mul_neg,mul_one,mul_neg,F.vecSquare,h.2.1,one_smul]

theorem volumeEq {x y z a b c : I → ℝ} (u : F.frame x y z) (v : F.frame a b c)
    (h : sameOrientation x y z a b c) :
    F.vec c * F.rotation a b = F.vec z * F.rotation x y := by
  obtain ⟨M,hm,r⟩ := h
  obtain ⟨p,q,s⟩ := F.rowsToClifford r
  have e : F.vec c * F.rotation a b = M.det • (F.vec z * F.rotation x y) := by
    apply smul_right_injective (Mat ℝ N) (by norm_num : (6:ℝ) ≠ 0)
    change (6:ℝ) • (F.vec c * F.rotation a b) = (6:ℝ) • (M.det • (F.vec z * F.rotation x y))
    rw [←F.triad v,p,q,s,determinant,F.triad u,smul_comm]
  have w := F.triadSquared v
  rw [e,smul_mul_assoc,mul_smul_comm,F.triadSquared u,smul_smul] at w
  by_cases hn : (1:Mat ℝ N) = 0
  · have z0 (T : Mat ℝ N) : T = 0 := by rw [←one_mul T,hn,zero_mul]
    exact (z0 _).trans (z0 _).symm
  have m : M.det * M.det = 1 := by
    apply smul_left_injective ℝ (show -(1:Mat ℝ N) ≠ 0 from neg_ne_zero.mpr hn)
    exact w.trans (one_smul ℝ _).symm
  have a1 : M.det = 1 := by nlinarith
  rw [e,a1,one_smul]

theorem metricEq {x y z a b c : I → ℝ} (u : F.frame x y z) (v : F.frame a b c)
    (h : sameOrientation x y z a b c) :
    F.metric a b c = F.metric x y z := by
  rw [metric,metric,invPlane,invPlane,Matrix.mul_assoc,F.volumeEq u v h,Matrix.mul_assoc]

end
end KSClifford.System
