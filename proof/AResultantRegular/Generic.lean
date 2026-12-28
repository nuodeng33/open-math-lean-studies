module

public import AResultantRegular.Path
public import AResultantRegular.RealOpen
public import AQuadric.Hessian

@[expose] public section
namespace MultiplicationBudget.AResultant.Regular
open Polynomial AQuadric AQuadricParam AResultant.Generic Filter Topology
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

theorem bieval_jacobian_nonsingular (p : Pencil ℝ) (h : p.Bounds)
    (hc : IsCoprime p.c p.c.derivative) (l u : ℝ) (hc0 : p.c.eval l≠0)
    (hsep : p.Q.Separable) (hcom : p.common l u) :
    deriv (fun s=>bieval p.f (s,l)) u * deriv (fun s=>bieval p.g (u,s)) l -
      deriv (fun s=>bieval p.f (u,s)) l * deriv (fun s=>bieval p.g (s,l)) u ≠ 0 := by
  let a := deriv (fun s=>bieval p.f (s,l)) u
  let b := deriv (fun s=>bieval p.f (u,s)) l
  let c := deriv (fun s=>bieval p.g (s,l)) u
  let d := deriv (fun s=>bieval p.g (u,s)) l
  intro he
  change a*d-b*c=0 at he
  by_cases ha : a=0
  · by_cases hc' : c=0
    · exact vertical_exclusion p h hc l u hc0 hsep hcom
        ((bieval_derivative_u p.f u l).symm.trans ha)
        ((bieval_derivative_u p.g u l).symm.trans hc')
    · let k := -d/c
      have h1 : k*a+b=0 := by rw [ha,mul_zero,zero_add]; rw [ha,zero_mul,zero_sub,neg_eq_zero] at he; exact (mul_eq_zero.mp he).resolve_right hc'
      have h2 : k*c+d=0 := by dsimp [k]; field_simp; ring
      exact horizontal_exclusion p h hc l u k hc0 hsep hcom h1 h2
  · let k := -b/a
    have h1 : k*a+b=0 := by dsimp [k]; field_simp; ring
    have h2 : k*c+d=0 := by dsimp [k]; field_simp; nlinarith [he]
    exact horizontal_exclusion p h hc l u k hc0 hsep hcom h1 h2

theorem actualFullOpen_hessian (d : Input ℝ) (hop : specialize d actualFullOpen≠0)
    (x : Point ℝ) (hs : d.system x) : d.General ∧ d.conic x.l≠0 ∧ x.u≠0 ∧ d.hessian x.u x.l≠0 := by
  obtain ⟨hG,hc0,hu⟩ := actualFullOpen_real_chart d hop x hs
  obtain ⟨_,_,_,_,hsep⟩ := actual_principal_conditions d _ hop
  let p := d.resultantPencil
  have hcp : p.c.eval x.l≠0 := by change d.resultantPencil.c.eval x.l≠0; rw [d.pencil_c_eval]; exact div_ne_zero hc0 (by norm_num)
  have hcom : p.common x.l x.u := ((d.system_iff_common hG.k hu).mp hs).2.2
  obtain ⟨hfx,hfy⟩ := (d.pencil_common_iff x.u x.l hu).mp hcom
  have H := bieval_jacobian_nonsingular p (d.pencil_bounds hG.t) (d.pencil_c_coprime hG.smooth) x.l x.u hcp hsep hcom
  have h1 : (fun s=>bieval p.f (s,x.l)) =ᶠ[𝓝 x.u] (fun s=>d.fx s x.l) := by
    filter_upwards [continuousAt_id.eventually_ne hu] with s hsu
    exact d.pencil_f_eval s x.l hsu
  have h2 : (fun s=>bieval p.f (x.u,s)) = (fun s=>d.fx x.u s) := funext fun s=>d.pencil_f_eval x.u s hu
  have h3 : (fun s=>bieval p.g (s,x.l)) =ᶠ[𝓝 x.u] (fun s=>d.fy s x.l/2) := by
    filter_upwards [continuousAt_id.eventually_ne hu] with s hsu
    exact d.pencil_g_eval s x.l hsu
  have h4 : (fun s=>bieval p.g (x.u,s)) = (fun s=>d.fy x.u s/2) := funext fun s=>d.pencil_g_eval x.u s hu
  rw [h1.deriv_eq,h2,h3.deriv_eq,h4,deriv_div_const,deriv_div_const] at H
  refine ⟨hG,hc0,hu,?_⟩
  intro hz
  have hd := d.determinant hu hfx hfy
  rw [hz,mul_zero] at hd
  have hj : AQuadric.Input.jacobian d.fx d.fy x.u x.l=0 := (mul_eq_zero.mp hd).resolve_left hu
  unfold AQuadric.Input.jacobian at hj
  apply H
  linarith
end
end MultiplicationBudget.AResultant.Regular
