import AffineFamily
namespace MF01.General
open Set MvPolynomial
noncomputable section
variable {P₀ : Type*} [NormedAddCommGroup P₀] [NormedSpace ℝ P₀] [FiniteDimensional ℝ P₀]

/-- Exact high-row shape from the original leading coefficient equations. -/
def AffineFamily.HighShape (F : AffineFamily P₀) : Prop :=
  ∀ p : P₀, ∀ x:R3,
    F.value (p,x) 0 = x 0*(2*x 1 + F.A p*x 0+F.L p 0 0) ∧
    F.value (p,x) 1 = x 0*(2*x 2 + F.B p*x 0+F.L p 1 0)

def zeroSet (F:AffineFamily P₀) : Set (P₀ × R3) := {w | F.value w=0}

def zeroParam (F : AffineFamily P₀) (i : Fin 3) (w : P₀ × ℝ) : P₀ × R3 :=
  (w.1,if i=0 then ![w.2,-(F.A w.1*w.2+F.L w.1 0 0)/2,-(F.B w.1*w.2+F.L w.1 1 0)/2]
    else if i=1 then ![0,w.2,-(F.L w.1 2 1*w.2+F.v w.1 2)/(2*w.2+F.L w.1 2 2)]
    else ![0,-F.L w.1 2 2/2,w.2])

def zeroDomain (F:AffineFamily P₀) (i:Fin 3) : Set (P₀ × ℝ) :=
  if i=1 then {w | 2*w.2+F.L w.1 2 2≠0} else univ

omit [FiniteDimensional ℝ P₀] in
theorem zeroParam_diff {F:AffineFamily P₀} (h:F.Smooth) (i:Fin 3) :
    DifferentiableOn ℝ (zeroParam F i) (zeroDomain F i) := by
  rcases h with ⟨hA,hB,hC,hL,hv⟩
  have dA := hA.differentiable one_ne_zero
  have dB := hB.differentiable one_ne_zero
  have dL : ∀ i j, Differentiable ℝ (fun p=>F.L p i j) := fun i j => (hL i j).differentiable one_ne_zero
  have dv : ∀ i, Differentiable ℝ (fun p=>F.v p i) := fun i => (hv i).differentiable one_ne_zero
  fin_cases i
  · apply Differentiable.differentiableOn
    unfold zeroParam
    simp only [Fin.isValue]
    apply differentiable_fst.prodMk
    apply differentiable_pi.mpr
    intro j
    fin_cases j <;> simp <;> fun_prop
  · unfold zeroParam zeroDomain
    simp only [Fin.isValue]
    apply differentiable_fst.differentiableOn.prodMk
    apply differentiableOn_pi.mpr
    intro j
    fin_cases j
    · simp
    · simp; exact differentiable_snd.differentiableOn
    · simp
      simp_rw [div_eq_mul_inv]
      have hn : DifferentiableOn ℝ (fun x : P₀ × ℝ => -F.v x.1 2 + -(F.L x.1 2 1*x.2)) {w | 2*w.2+F.L w.1 2 2≠0} := by fun_prop
      have hd : DifferentiableOn ℝ (fun x : P₀ × ℝ => 2*x.2+F.L x.1 2 2) {w | 2*w.2+F.L w.1 2 2≠0} := by fun_prop
      exact hn.fun_mul (hd.inv fun _ hw => hw)
  · apply Differentiable.differentiableOn
    unfold zeroParam
    simp only [Fin.isValue]
    apply differentiable_fst.prodMk
    apply differentiable_pi.mpr
    intro j
    fin_cases j
    all_goals simp
    fun_prop

omit [FiniteDimensional ℝ P₀] in
theorem zero_cover {F:AffineFamily P₀} (h:F.Smooth) (hshape:F.HighShape) :
    HasThinCover (P₀ × ℝ) (zeroSet F) := by
  refine ⟨fun n => zeroParam F (if n=0 then 0 else if n=1 then 1 else 2),
    fun n => zeroDomain F (if n=0 then 0 else if n=1 then 1 else 2),
    fun n => zeroParam_diff h _,?_⟩
  rintro ⟨p,u⟩ hu
  have hc (j:Fin 3) : F.value (p,u) j=0 := congrFun hu j
  by_cases ha : u 0 = 0
  · have h3 := hc 2
    simp [AffineFamily.value,evalVec,affineQuadrics,quadrics,ha] at h3
    by_cases hb : 2*u 1 + F.L p 2 2 = 0
    · refine mem_iUnion.mpr ⟨2, ⟨(p,u 2),by simp [zeroDomain],?_⟩⟩
      simp only [zeroParam,Nat.reduceEqDiff,ite_false,Fin.isValue,Fin.reduceEq]
      congr 1
      funext j
      fin_cases j
      all_goals simp [ha]
      linarith
    · refine mem_iUnion.mpr ⟨1, ⟨(p,u 1),by simpa [zeroDomain] using hb,?_⟩⟩
      simp only [zeroParam,Nat.one_ne_zero,ite_false,ite_true,Fin.isValue,Fin.reduceEq]
      congr 1
      funext j; fin_cases j <;> simp [ha]
      apply (div_eq_iff hb).mpr
      linarith
  · have H := hshape p u
    rw [hc 0] at H
    have h0 : 2*u 1+F.A p*u 0+F.L p 0 0=0 := by
      exact (mul_eq_zero.mp H.1.symm).resolve_left ha
    have h1 : 2*u 2+F.B p*u 0+F.L p 1 0=0 := by
      rw [hc 1] at H
      exact (mul_eq_zero.mp H.2.symm).resolve_left ha
    refine mem_iUnion.mpr ⟨0, ⟨(p,u 0),by simp [zeroDomain],?_⟩⟩
    simp only [zeroParam,ite_true,Fin.isValue]
    congr 1
    funext j; fin_cases j <;> simp <;> linarith

#print axioms zero_cover
end
end MF01.General
