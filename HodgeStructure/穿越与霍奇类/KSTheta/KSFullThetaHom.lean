import KSFullThetaSimple

namespace KSSeed
open Complex
open scoped Matrix
noncomputable section

def alongU (n : ℕ) (z : ℂ) : R2 := !![1,0;0,(phase n z)⁻¹]
def alongV (n : ℕ) (u v : ℂ) : R2 :=
  !![1,theta u * ladder n v;0,phase n v]

theorem stepU (n : ℕ) (u v : ℂ) : step ((0,n),(0,0)) (u,v) = alongU n u := by
  simp [step,alongU,divide,phaseZero,ladderZero]

theorem stepV (n : ℕ) (u v : ℂ) : step ((0,0),(0,n)) (u,v) = alongV n u v := by
  simp [step,alongV,divide,phaseZero]

theorem stepReal (i j : ℤ) (x : Pair) : step ((i,0),(j,0)) x = 1 := by
  simpa [step,divide,phaseZero,ladderZero] using stepZero x

structure Hom (n : ℕ) (g : ℂ → ℂ → R2) : Prop where
  du : ∀ v i j, Differentiable ℂ (fun u => g u v i j)
  dv : ∀ u i j, Differentiable ℂ (fun v => g u v i j)
  pu : ∀ u v, g (u+n) v = g u v
  pv : ∀ u v, g u (v+n) = g u v
  iu : ∀ u v, g (u+n*I) v * alongU n u = alongU n u * g u v
  iv : ∀ u v, g u (v+n*I) * alongV n u v = alongV n u v * g u v

namespace Hom
variable {n : ℕ} {g : ℂ → ℂ → R2} (h : Hom n g) (hn : 0 < n)
include h hn

theorem lowerLeft (u v : ℂ) : g u v 1 0 = 0 := by
  apply negativeKills n hn (h.du v 1 0) (fun z => by rw [h.pu]) _ u
  intro z
  have k := congrFun (congrFun (h.iu z v) 1) 0
  simp [alongU,Matrix.mul_apply,Fin.sum_univ_two] at k
  rw [k,mul_inv_cancel_left₀ (unit _ _)]

theorem diagonal (u v : ℂ) (i : Fin 2) : g u v i i = g 0 0 i i := by
  have uEq (z : ℂ) : g (z+n*I) v i i = g z v i i := by
    have k := congrFun (congrFun (h.iu z v) i) i
    fin_cases i <;> simp [alongU,Matrix.mul_apply,Fin.sum_univ_two] at k ⊢
    · exact k
    exact mul_right_cancel₀ (inv_ne_zero (unit n z)) (k.trans (mul_comm _ _))
  have vEq (z : ℂ) : g 0 (z+n*I) i i = g 0 z i i := by
    have k := congrFun (congrFun (h.iv 0 z) i) i
    fin_cases i <;> simp [alongV,Matrix.mul_apply,Fin.sum_univ_two,h.lowerLeft hn] at k ⊢
    · exact k
    exact mul_right_cancel₀ (unit n z) (k.trans (mul_comm _ _))
  exact (constant n hn (h.du v i i) (fun z => by rw [h.pu]) uEq u 0).trans
    (constant n hn (h.dv 0 i i) (fun z => by rw [h.pv]) vEq v 0)

theorem upperEq (u v : ℂ) :
    phase n v * g u (v+n*I) 0 1 = g u v 0 1 +
      ((g 0 0 1 1 - g 0 0 0 0)*theta u) * ladder n v := by
  have k := congrFun (congrFun (h.iv u v) 0) 1
  simp [alongV,Matrix.mul_apply,Fin.sum_univ_two,h.diagonal hn u (v+n*I) 0,h.diagonal hn u v 1] at k
  linear_combination k

theorem equalDiagonals : g 0 0 1 1 = g 0 0 0 0 := by
  obtain ⟨u,a⟩ := nonzero
  have k := noLarge _ (fun v => g u v 0 1) (h.dv u 0 1) n hn
    (fun v => by rw [h.pv]) (h.upperEq hn u)
  exact sub_eq_zero.mp ((mul_eq_zero.mp k).resolve_right a)

theorem upperRight (u v : ℂ) : g u v 0 1 = 0 := by
  apply negativeKills n hn (h.dv u 0 1) (fun z => by rw [h.pv]) _ v
  intro z
  rw [h.upperEq hn,h.equalDiagonals hn,sub_self,zero_mul,zero_mul,add_zero]

theorem scalar (u v : ℂ) : g u v = g 0 0 0 0 • (1:R2) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h.lowerLeft hn,h.upperRight hn,
    h.diagonal hn u v,h.equalDiagonals hn]

end Hom
end
end KSSeed
