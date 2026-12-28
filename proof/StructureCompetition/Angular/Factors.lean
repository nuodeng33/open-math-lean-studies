module

public import StructureCompetition.Angular.Proper

/-! Every proper homogeneous coordinate pair splits into nondegenerate real-linear complex factors. -/

@[expose] public section

namespace StructureCompetition.Angular
open Filter Topology Set
noncomputable section

open Real

open Polynomial
open scoped Polynomial

def factor (a z : ℂ) := (z.im:ℂ)-z.re*a

theorem factor_real (a z : ℂ) : (factor a z).re=z.im-z.re*a.re := by
  rw [factor,Complex.sub_re,Complex.ofReal_re,Complex.re_ofReal_mul]

theorem factor_imag (a z : ℂ) : (factor a z).im= -(z.re*a.im) := by
  rw [factor,Complex.sub_im,Complex.ofReal_im,Complex.im_ofReal_mul,zero_sub]

theorem factor_ne {a z : ℂ} (ha : a.im≠0) (hz : z≠0) : factor a z≠0 := by
  intro he
  have hi := factor_imag a z
  have hr := factor_real a z
  rw [he,Complex.zero_im,eq_neg_iff_add_eq_zero,zero_add] at hi
  have hx := (mul_eq_zero.mp hi).resolve_right ha
  rw [he,Complex.zero_re,hx,zero_mul,sub_zero] at hr
  exact hz (Complex.ext hx hr.symm)

theorem evaluate_product {d : ℕ} {p : ℂ[X]} (hp : p.natDegree=d) (z : ℂ) :
    evaluate d p z=p.leadingCoeff*(p.roots.map (fun a => factor a z)).prod := by
  have sp := IsAlgClosed.splits p
  have he := sp.natDegree_eq_card_roots.symm.trans hp
  by_cases hz : z.re=0
  · have hi : z=z.im • Complex.I := by
      simpa only [hz,Complex.ofReal_zero,zero_add,Complex.real_smul] using (Complex.re_add_im z).symm
    conv_lhs => rhs;rw [hi]
    rw [evaluate_scale,evaluate_vertical,Complex.real_smul,Complex.ofReal_pow]
    simp only [factor,hz,Complex.ofReal_zero,zero_mul,sub_zero,Multiset.map_const',
      Multiset.prod_replicate,he,leadingCoeff,hp]
    exact mul_comm _ _
  have hi (a) : factor a z=z.re*((↑(z.im/z.re:ℝ):ℂ)-a) := by
    rw [factor,mul_sub,←Complex.ofReal_mul,mul_div_cancel₀ _ hz]
  rw [evaluate_chart hp.le hz,sp.eval_eq_prod_roots]
  simp only [hi,Multiset.prod_map_mul,Multiset.map_const',Multiset.prod_replicate,he]
  ring

theorem Planar.factorization {d : ℕ} {f : ℂ → ℂ} (h : Planar d f) (hr : RegularRays f) :
    ∃ (c : ℂ) (W : Multiset ℂ), c≠0 ∧ W.card=d ∧ (∀ a∈W, a.im≠0) ∧
      ∀ z, f z=c*(W.map (fun a => factor a z)).prod := by
  obtain ⟨p,hp,rfl⟩ := h
  have hf : Planar d (evaluate d p) := ⟨p,hp,rfl⟩
  have hn : p.coeff d≠0 := by rw [←evaluate_vertical];exact hf.nonzero hr Complex.I_ne_zero
  have hd := natDegree_eq_of_le_of_coeff_ne_zero hp hn
  have hc : p.leadingCoeff≠0 := by rw [leadingCoeff,hd];exact hn
  refine ⟨p.leadingCoeff,p.roots,hc,(IsAlgClosed.splits p).natDegree_eq_card_roots.symm.trans hd,
    ?_,evaluate_product hd⟩
  intro a ha hzero
  have hr' : (1:ℂ)+a.re*Complex.I≠0 := by
    intro he
    have := congrArg Complex.re he
    simp at this
  apply hf.nonzero hr hr'
  have he := (Polynomial.mem_roots (leadingCoeff_ne_zero.mp hc)).mp ha
  rw [evaluate_horizontal hp,show (a.re:ℂ)=a by
    simpa [hzero] using Complex.re_add_im a]
  exact he

end
end StructureCompetition.Angular
