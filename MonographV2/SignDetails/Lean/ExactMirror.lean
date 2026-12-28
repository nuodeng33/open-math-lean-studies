module
public import SignBudget.AsymExplicit

/-! Exact endpoint orders of the same four-product block used in
the whole-interval sixty-fold bound of §10.3. -/
@[expose] public section
open Set Polynomial
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace SignBudget.Asymmetric.Book

private theorem mul_mem_bound {s A b : ℝ} (hs : 0 ≤ s) (hb : b ∈ Icc 0 A) :
    b*s ∈ Icc 0 (A*s) := ⟨mul_nonneg hb.1 hs,mul_le_mul_of_nonneg_right hb.2 hs⟩

theorem exact_block : ∃ (P : Poly) (u v : ℝ → ℝ),
    Feasible 4 P ∧ Continuous u ∧ Continuous v ∧ 0 < u 1 ∧ 0 < v (-1) ∧
    (∀ x : ℝ, 1-P.eval x = u x*(1-x)^10 ∧ 1+P.eval x = v x*(1+x)^6) ∧
    bounds P := by
  obtain ⟨t,k,ht,hf,hk,hs⟩ := bounded_roots
  obtain ⟨Q,hQ,he⟩ := family_build hf hk hs
  let P := C (-1) + C (-4004/t) * (Q.comp input)
  have hp : Feasible 4 P := by
    obtain ⟨S,hS,hq⟩ := input_feasible.comp hQ
    exact ⟨S,hS,S.add_mem (hS.const_mem _) (scale _ hq)⟩
  have ht' : 0 < t := by linarith [ht.1]
  have hw : 2002/t ∈ Icc (2658:ℝ) 2670 :=
    ⟨(le_div_iff₀ ht').mpr (by linarith [ht.2]),(div_le_iff₀ ht').mpr (by linarith [ht.1])⟩

  let right := fun x : ℝ => (R (1/2+1/2*x)+2002/t*(1/2+1/2*x)^6)/512
  let left := fun x : ℝ => (L (1-(1/2+1/2*x))-2002/t*(1-(1/2+1/2*x))^10)/32
  have both (x : ℝ) : 1-P.eval x = right x*(1-x)^10 ∧ 1+P.eval x = left x*(1+x)^6 := by
    let y := 1/2+1/2*x
    let z := 1-y
    have hm : P.eval x = -1 + (-4004/t)*target t y := by
      simp only [P,input,y,eval_add,eval_mul,eval_C,eval_X,eval_comp,he]
    have he₁ : 1-P.eval x = ((R y+2002/t*y^6)/512)*(1-x)^10 := by
      rw [hm,show target t y = (y-1)^10*(y^6+t*rightFactor y)-t/2002 by
        linarith only [right_factor t y]]
      have heq : R y = 2002*rightFactor y := by unfold R rightFactor;ring
      rw [heq,show 1-x = -2*(y-1) by unfold y;ring]
      field_simp
      ring
    have he₂ : 1+P.eval x = ((L z-2002/t*z^10)/32)*(1+x)^6 := by
      have heq : L z = -2002*leftFactor y := by unfold z L leftFactor;ring
      rw [hm,heq,show 1+x = 2*y by unfold y;ring]
      unfold target z
      field_simp
      ring
    exact ⟨he₁,he₂⟩
  refine ⟨P,right,left,hp,?_,?_,?_,?_,both,?_⟩
  · unfold right R
    fun_prop
  · unfold left L
    fun_prop
  · norm_num [right,R]
    linarith [hw.1,hw.2]
  · norm_num [left,L]
    linarith [hw.1,hw.2]
  intro x hx
  let y := 1/2+1/2*x
  let z := 1-y
  have hy : y ∈ Icc (0:ℝ) 1 := by
    unfold y; constructor <;> linarith [hx.1,hx.2]
  have hz : z ∈ Icc (0:ℝ) 1 := by
    unfold z; constructor <;> linarith [hy.1,hy.2]
  rw [(both x).1,(both x).2]
  have h1 : 0 ≤ 1-x := by linarith [hx.2]
  have h2 : 0 ≤ 1+x := by linarith [hx.1]
  exact ⟨mul_mem_bound (pow_nonneg h1 10) (R_bounds hy hw),
    mul_mem_bound (pow_nonneg h2 6) (L_bounds hz hw)⟩

private theorem raise_step {x y B C T : ℝ} {m n : ℕ}
    (h : y ∈ Icc 0 (B*x^m)) (hc : 0 ≤ C)
    (hs : C*B^n ≤ T) (hx : 0 ≤ x) :
    C*y^n ≤ T*x^(m*n) := by
  have hp := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.1 h.2 n) hc
  rw [mul_pow,←mul_assoc,←pow_mul] at hp
  exact hp.trans (mul_le_mul_of_nonneg_right hs (by positivity))

theorem exact_mirror : ∃ (P : Poly) (u v : ℝ → ℝ),
    Feasible 4 P ∧ Continuous u ∧ Continuous v ∧ 0 < u 1 ∧ 0 < v (-1) ∧
    (∀ x : ℝ, 1-P.eval x = u x*(1-x)^10 ∧ 1+P.eval x = v x*(1+x)^6) ∧
    Feasible 8 (-(P.comp (-P))) ∧
    ∀ x ∈ Icc (-1:ℝ) 1,
      1+P.eval (-P.eval x) ∈ Icc 0 (C₆₀*(1-x)^60) ∧
      1-P.eval (-P.eval x) ∈ Icc 0 (C₆₀*(1+x)^60) := by
  obtain ⟨P,u,v,hP,hu,hv,pu,pv,eq,h⟩ := exact_block
  have hneg : Feasible 4 (-P) := by
    obtain ⟨S,hS,hp⟩ := hP
    exact ⟨S,hS,S.neg_mem hp⟩
  let Q := -(P.comp (-P))
  have hQ : Feasible 8 Q := by
    obtain ⟨S,hS,hp⟩ := hneg.comp hP
    exact ⟨S,hS,S.neg_mem hp⟩
  refine ⟨P,u,v,hP,hu,hv,pu,pv,eq,hQ,?_⟩
  intro x hx
  obtain ⟨hp,hn⟩ := h x hx
  have hf : -P.eval x ∈ Icc (-1:ℝ) 1 := by constructor <;> linarith [hp.1,hn.1]
  obtain ⟨h₁,h₂⟩ := h _ hf
  rw [←sub_eq_add_neg] at h₂
  rw [sub_neg_eq_add] at h₁
  refine ⟨⟨h₂.1,h₂.2.trans ?_⟩,⟨h₁.1,h₁.2.trans ?_⟩⟩
  · exact raise_step (x:=1-x) (B:=C₁₀) (C:=C₆) (T:=C₆₀) (m:=10) (n:=6) hp (by norm_num [C₆])
      (by norm_num [C₆,C₁₀,C₆₀]) (by linarith [hx.2])
  · exact raise_step (x:=1+x) (B:=C₆) (C:=C₁₀) (T:=C₆₀) (m:=6) (n:=10) hn (by norm_num [C₁₀])
      (by norm_num [C₆,C₁₀,C₆₀]) (by linarith [hx.1])


#print axioms exact_block
#print axioms exact_mirror
end SignBudget.Asymmetric.Book
end
