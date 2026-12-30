import LiftBook

namespace SharedLift
open Metric StructureCompetition
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι P : Type*}
variable {D : Family ι P E} [Finite ι] [Nonempty ι]
variable [FiniteDimensional ℝ E] [Nontrivial E]


omit [Finite ι] [Nonempty ι] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem adversary {A B : Finset P} {k : ℕ} {δ r : ℝ}
    (h : Robust D A B k δ r) (hr : 0 ≤ r) (hd : 0 ≤ δ) {x : E}
    (hx : x ∈ sphere (0:E) 1) :
    ∃ p ∈ B, p ∉ A ∧ r + δ ≤ ⟪x,D.obs p⟫ := by
  let f (p : P) := D.obs p - δ • x
  have e (p : P) (_ : p ∈ B) : dist (D.obs p) (f p) ≤ δ := by
    rw [dist_eq_norm, show D.obs p - f p = δ • x by unfold f; abel, norm_smul,
      Real.norm_eq_abs,abs_of_nonneg hd, mem_sphere_zero_iff_norm.mp hx,mul_one]
  obtain ⟨y,⟨p,⟨hp,hn,_⟩,rfl⟩,hy⟩ := testHull hx (h ∅ (by simp) f e) hr
  rw [show f p = D.obs p - δ • x from rfl, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp hx] at hy
  exact ⟨p,hp,hn,by linarith⟩

theorem obstruction (hd : Round D) {j : ℕ} (hj : 1 ≤ j)
    {A B : Finset P} {k : ℕ} {δ r : ℝ} {T : Finset ι} (ht : T.Nonempty)
    (hc : T.card ≤ j) (hb : Extension D A B T)
    (h : Robust D A B k δ r) (hr : 0 ≤ r) (hδ : 0 ≤ δ) :
    r + δ ≤ 1 - (angle D j)^2/2 := by
  obtain ⟨hs,hn⟩ := compactUnit (E:=E)
  have hit (x : E) (hx : x ∈ sphere (0:E) 1) :
      ∃ i ∈ T, ∃ y ∈ D.ideal i, dist x y ^ 2 ≤ 2 - 2*(r+δ) := by
    obtain ⟨p,hp,hg,hi⟩ := adversary h hr hδ hx
    refine ⟨D.label p,hb.2.2 _ hp hg,D.obs p,hd.2.2 p,?_⟩
    rw [chord x _ hx (hd.2.1 _ (hd.2.2 p))]
    linarith
  have non : 0 ≤ 2 - 2*(r+δ) := by
    obtain ⟨x,hx⟩ := hn
    obtain ⟨i,hi,y,hy,hp⟩ := hit x hx
    exact (sq_nonneg _).trans hp
  have cmp : angle D j ≤ Real.sqrt (2 - 2*(r+δ)) := by
    apply (W_le_iff_closed_nbhd_cover D.ideal hs hn hj _).mpr
    refine ⟨T,ht,hc,?_⟩
    intro x hx
    obtain ⟨i,hi,y,hy,hp⟩ := hit x hx
    refine Set.mem_iUnion₂.mpr ⟨i,hi,?_⟩
    change strategyErr D.ideal i x ≤ _
    unfold strategyErr closedAttainable
    rw [infDist_closure]
    exact (infDist_le_dist_of_mem hy).trans (Real.le_sqrt_of_sq_le hp)
  have nn : 0 ≤ angle D j := by
    obtain ⟨U,_,_,hU⟩ := selectMenu D hj
    obtain ⟨x,hx⟩ := hn
    obtain ⟨i,_,he⟩ := hU x hx
    exact infDist_nonneg.trans he
  have hc' := pow_le_pow_left₀ nn cmp 2
  rw [Real.sq_sqrt non] at hc'
  linarith

end
end SharedLift
