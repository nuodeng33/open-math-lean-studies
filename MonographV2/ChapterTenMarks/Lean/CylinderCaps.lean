import Cylinder
namespace Chapter10.WeakJacobian.Paper.Pert.Cylinder
open Set Filter Topology
noncomputable section
def sphere (r:ℝ) : Set Slice3 := {x | radiusSq x=r^2}
def pole (r d:ℝ) : Slice3 := ![d*r,0,0]
theorem pole_mem (r d:ℝ) (hd:d^2=1) : pole r d ∈ sphere r := by
  change radiusSq (pole r d)=r^2
  rw [radiusSq,Fin.sum_univ_three]
  simp [pole]
  linear_combination r^2*hd
theorem pole_not_punctured (r d:ℝ) : pole r d ∉ punctured r := by
  intro h
  have hh:=h.2
  simp [pole] at hh
theorem sphere_split (r:ℝ) (_hr:0<r) : sphere r = punctured r ∪ {pole r 1,pole r (-1)} := by
  ext x
  constructor
  · intro hx
    by_cases H:0<x 1^2+x 2^2
    · exact Or.inl ⟨hx,H⟩
    · have a:x 1=0:=by nlinarith [sq_nonneg (x 2)]
      have b:x 2=0:=by nlinarith [sq_nonneg (x 1)]
      have h:=hx
      change radiusSq x=r^2 at h
      rw [radiusSq,Fin.sum_univ_three,a,b] at h
      have h0:x 0=r ∨ x 0= -r:=by
        have H':(x 0-r)*(x 0+r)=0:=by nlinarith
        rcases mul_eq_zero.mp H' with ee|ee <;> [left;right] <;> linarith
      right
      rcases h0 with e|e
      · left
        funext i; fin_cases i <;> simp [pole,a,b,e]
      · right
        funext i; fin_cases i <;> simp [pole,a,b,e]
  · intro h
    rcases h with h|h
    · exact h.1
    · rcases h with h|h
      · rw [h]; exact pole_mem r 1 (by norm_num)
      · rw [h]; exact pole_mem r (-1) (by norm_num)
theorem tail_near_pole (r:ℝ) (hr:0<r) (d:ℝ) (hd:d^2=1) (M:ℝ) :
    ∀ᶠ x in 𝓝 (pole r d), ∀ hx:x∈punctured r, M < d*(backward ⟨x,hx⟩).2 := by
  have cr:Continuous rho:=by
    unfold rho
    exact (((continuous_apply 1).pow 2).add ((continuous_apply 2).pow 2)).sqrt
  have cx:Continuous (fun x:Slice3 => d*x 0):=continuous_const.mul (continuous_apply 0)
  have cp : rho (pole r d)=0 := by simp [rho,pole]
  have c0 : d*pole r d 0=r:=by
    simp [pole]
    linear_combination r*hd
  have he1 : ∀ᶠ x in 𝓝 (pole r d), r/2 < d*x 0 :=
    (cx.continuousAt.eventually (p:=(r/2 < ·))) (by change _ ∈ 𝓝 (d*pole r d 0); rw [c0]; exact Ioi_mem_nhds (by linarith))
  have he2 : ∀ᶠ x in 𝓝 (pole r d), rho x < r/(2*(abs M+1)) :=
    (cr.continuousAt.eventually (p:=(· < r/(2*(abs M+1))))) (by rw [cp]; exact Iio_mem_nhds (by positivity))
  filter_upwards [he1,he2] with x h1 h2 hx
  have hp:=rho_pos (⟨x,hx⟩:punctured r)
  change M<d*(x 0/rho x)
  rw [←mul_div_assoc,lt_div_iff₀ hp]
  have hb:0<abs M+1:=by positivity
  have hh := (lt_div_iff₀ (show 0<2*(abs M+1) by positivity)).mp h2
  have hM := le_abs_self M
  nlinarith [mul_le_mul_of_nonneg_right hM hp.le,mul_pos hb hp]

def poleCurve (r d t:ℝ) : Slice3 := ![d*Real.sqrt (r^2-t^2),t,0]
theorem poleCurve_start (r d:ℝ) (hr:0<r) : poleCurve r d 0=pole r d := by
  funext i
  fin_cases i <;> simp [poleCurve,pole,Real.sqrt_sq_eq_abs,abs_of_pos hr]
theorem poleCurve_continuous (r d:ℝ) : Continuous (poleCurve r d) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [poleCurve] <;> fun_prop
theorem poleCurve_mem (r d t:ℝ) (hr:0<r) (hd:d^2=1) (ht:0<t) (tr:t<r) :
    poleCurve r d t ∈ punctured r := by
  refine ⟨?_,?_⟩
  · rw [radiusSq,Fin.sum_univ_three]
    simp [poleCurve, mul_pow, hd, Real.sq_sqrt (show 0≤r^2-t^2 by nlinarith)]
  · simp [poleCurve]; positivity
theorem pole_closure_of_tail (r:ℝ) (hr:0<r) (d:ℝ) (hd:d^2=1) (M:ℝ)
    (A:Set (C×ℝ)) (hA:∀ p, M<d*p.2 → p∈A) :
    pole r d ∈ closure (forward r '' A) := by
  have ht : Tendsto (poleCurve r d) (𝓝[>] (0:ℝ)) (𝓝 (pole r d)) := by
    rw [←poleCurve_start r d hr]
    exact (poleCurve_continuous r d).continuousAt.continuousWithinAt
  apply mem_closure_of_tendsto ht
  have e := ht.eventually (tail_near_pole r hr d hd M)
  have hp : ∀ᶠ t:ℝ in 𝓝[>] (0:ℝ), 0<t := self_mem_nhdsWithin
  have hm : ∀ᶠ t:ℝ in 𝓝[>] (0:ℝ), t<r := nhdsWithin_le_nhds (Iio_mem_nhds hr)
  filter_upwards [e,hp,hm] with t he tp tr
  let x : punctured r := ⟨poleCurve r d t,poleCurve_mem r d t hr hd tp tr⟩
  exact ⟨backward x,hA _ (he x.property),forward_backward r hr x⟩
#print axioms sphere_split
#print axioms tail_near_pole
#print axioms pole_closure_of_tail
end
end Chapter10.WeakJacobian.Paper.Pert.Cylinder
