import GraftOpen

namespace EdgeAssembly
open Metric StructureCompetition SharedLift Finset
open scoped RealInnerProductSpace
noncomputable section
universe u v
variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T : Type*} [Fintype T]

theorem strictDirection {q : T → E} {x : E} (hx : x ∈ sphere (0:E) 1) {d : ℝ} (hd : 0 < d)
    (hp : inside q (d • x)) (hm : inside q ((-d) • x)) :
    ∃ i, d < ⟪x,q i⟫ := by
  obtain ⟨p,hp,h1,hq⟩ := hp
  obtain ⟨r,_,hr,he⟩ := hm
  have w (a : T → ℝ) (c : ℝ) (h : ∑ i, a i • q i = c • x) :
      ∑ i, a i * ⟪x,q i⟫ = c := by
    have h' := congrArg (fun y => ⟪x,y⟫) h
    change ⟪x,∑ i, a i • q i⟫ = ⟪x,c • x⟫ at h'
    simpa only [inner_sum,real_inner_smul_right,real_inner_self_eq_norm_sq,
      mem_sphere_zero_iff_norm.mp hx,one_pow,mul_one] using h'
  by_contra! h
  have hd' : ∀ i, ⟪x,q i⟫ = d := by
    intro i
    by_contra hn
    have hlt : ∑ j, p j * ⟪x,q j⟫ < ∑ j, p j*d := by
      apply sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (h j) (hp j).le)
      exact ⟨i,mem_univ _,mul_lt_mul_of_pos_left (lt_of_le_of_ne (h _) hn) (hp i)⟩
    rw [w _ _ hq,←sum_mul,h1,one_mul] at hlt
    exact lt_irrefl _ hlt
  have hz := w _ _ he
  simp_rw [hd'] at hz
  rw [←sum_mul,hr,one_mul] at hz
  linarith

variable [FiniteDimensional ℝ E] [Nontrivial E]

theorem uniform {q : T → E} {d : ℝ}
    (h : ∀ x ∈ sphere (0:E) 1, ∃ i, d < ⟪x,q i⟫) :
    ∃ t : ℝ, d < t ∧ ∀ x ∈ sphere (0:E) 1, ∃ i, t ≤ ⟪x,q i⟫ := by
  obtain ⟨hc,hn⟩ := compactUnit (E:=E)
  obtain ⟨x,hx⟩ := hn
  obtain ⟨i,_⟩ := h x hx
  have hu : (univ : Finset T).Nonempty := ⟨i,mem_univ i⟩
  let m (x : E) := univ.sup' hu (fun i => ⟪x,q i⟫)
  have hm : Continuous m :=
    Continuous.finset_sup'_apply (f:=fun i x => ⟪x,q i⟫) hu
      fun _ _ => continuous_id.inner continuous_const
  obtain ⟨y,hy,hmn⟩ := hc.exists_isMinOn ⟨x,hx⟩ hm.continuousOn
  obtain ⟨k,hk⟩ := h _ hy
  refine ⟨m y,hk.trans_le (le_sup' (fun i => ⟪y,q i⟫) (mem_univ k)),?_⟩
  intro z hz
  obtain ⟨j,_,hj⟩ := Finset.exists_mem_eq_sup' hu (fun i => ⟪z,q i⟫)
  exact ⟨j,(show m y ≤ m z from hmn hz).trans hj.le⟩

end
end EdgeAssembly
