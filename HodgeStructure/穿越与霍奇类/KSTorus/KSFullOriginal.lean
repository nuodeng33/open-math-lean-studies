import KSFullMetricPull

namespace KSTorus
open KSClifford KSFull KSEnergy
open scoped Matrix
noncomputable section

variable {L : T C → Type*} [∀ x, Fintype (L x)] {F : ∀ x, L x → M ℝ}
  {P U : M32} {w : FourWord} {s : ℚ}

/-- The original period obtains an actual representative on its
marked torus. The topological-class condition is equality up to
the exterior derivative of a periodic C¹ form on the cover. -/
def Returned (U : M32) (F : ∀ x, L x → M ℝ) (s : ℚ) (Z : KSClifford.Mat ℤ C)
    (r : ℚ) (G B : M ℝ) : Prop :=
  0 < r ∧ G.PosDef ∧ Adapted G U.J B ∧ faithful G ∧
  (∀ x i, (transported F Z x i)ᵀ = -transported F Z x i) ∧
  (∀ x, hyper U.J B (transported F Z x)) ∧
  represents (curv (L:=fun x => L (induce Z x)) (transported F Z)) ((s*r:ℚ):ℝ) ∧
  recorded (haar C) (curv (L:=fun x => L (induce Z x)) (transported F Z))
    (proportional ((s*r:ℚ):ℝ))

attribute [local irreducible] KSEnergy.faithful KSEnergy.metricPositive

theorem moveBack (cmp : actualTransfer U P w)
    {G B : M ℝ} (hg : metricPositive G) (g : faithful G) (a : Adapted G P.J B)
    (sk : ∀ x i, (F x i)ᵀ = -F x i) (hy : ∀ x, hyper P.J B (F x))
    (hc : represents (curv F) (s:ℝ)) :
    ∃ Z, Isogeny U P Z ∧ ∃ r G' B', Returned U F s Z r G' B' := by
  obtain ⟨_,_,p,t,hp,ht,Z,W,hz,k,l,i,j,n,_⟩ := cmp
  let d := ((p*t:ℕ):ℝ)
  let m := (p:ℚ)^4*actual.multiplier w^2
  let r := ((p*t:ℕ):ℚ)^4 / m
  have pos : 0 < p*t := mul_pos hp ht
  have dpos : 0 < d := by unfold d; exact_mod_cast pos
  have mpos : 0 < m := lt_of_le_of_ne (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (sq_nonneg _)) (Ne.symm n)
  have rpos : 0 < r := div_pos (pow_pos (Nat.cast_pos.mpr pos) 4) mpos
  have yx : R (Q Z) * R (Q W) = d • (1:M ℝ) := reverseProduct l
  have xy : R (Q W) * R (Q Z) = d • (1:M ℝ) := reverseProduct k
  have mp : (m:ℝ) ≠ 0 := by exact_mod_cast n
  have scale : scales (R (Q W)) (r:ℝ) (zL ℝ) := by
    have e : scales (R (Q Z)) (m:ℝ) (zL ℝ) := by
      simp only [m,Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast]
      exact (clearedQuartic _ hz).2
    have u : (r:ℝ) = d^4 / (m:ℝ) := by simp only [r,d,Rat.cast_div,Rat.cast_pow,Rat.cast_natCast]
    rw [u]
    exact inverseScale e xy mp
  have rep := representPull F W hc scale
  have h0 := adaptedTransfer a i.linear U.complex
  have m1 := positivityTransfer hg xy dpos.ne'
  have m2 := metricPosDef m1 h0.symm
  refine ⟨W,j,r,(R (Q Z))ᵀ * G * R (Q Z),(R (Q Z))ᵀ * B * R (Q Z),rpos,m2,
    h0,goodTransfer g xy dpos.ne',fun x m => liftSkew W (sk (induce W x) m),
    fun x m => primitiveTransfer yx j.linear (hy (induce W x) m),?_,?_⟩
  · rw [Rat.cast_mul]
    exact rep
  rw [Rat.cast_mul]
  exact coefficients rep

end
end KSTorus
