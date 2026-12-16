import O92Mixed

/-! # MAIS-O92: strict saddles and the flat-slice argument
No dynamical assumption is used for these finite-parameter statements. -/

open Real Filter Topology
namespace O92
noncomputable section

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem negative_of_mixed (H : E →L[ℝ] E →L[ℝ] ℝ) {d z : E}
    (hd : H d d = 0) (hm : H d z ≠ 0) (hs : H z d = H d z) :
    ∃ r : E, H r r < 0 := by
  let t := -(H z z + 1) / (2 * H d z)
  refine ⟨t • d + z, ?_⟩
  have ht : 2 * t * H d z = -(H z z + 1) := by unfold t; field_simp
  simp only [map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, hd, hs, mul_zero, zero_add]
  linarith

end

variable {G : Type*} [Fintype G] [AddGroup G] {β : ℝ}

def Mixed (p : Param G) :=
  (∃ c d, p (0,c) ≠ p (0,d)) ∨ (∃ c d, p (1,c) ≠ p (1,d))

section
variable [DecidableEq G]

private def sep (c d i : G) : ℝ := (if i = c then 1 else 0) - (if i = d then 1 else 0)

private def pulse (r : Fin 3) : Param G :=
  WithLp.toLp 2 (fun i => if i.1 = r ∧ i.2 = 0 then 1 else 0)

omit [AddGroup G] in
private theorem sep_pair (c d : G) (f : G → ℝ) :
    (∑ i, -(f i * sep c d i)) = f d - f c := by
  simp [sep, mul_sub, mul_ite, Finset.sum_sub_distrib]

omit [AddGroup G] in
private theorem sep_zero (c d : G) : ∑ i, sep c d i = 0 := by
  simp [sep, Finset.sum_sub_distrib]

omit [Fintype G] in
private theorem pulse0 : Input (pulse (G:=G) 0) := by
  intro c; simp [pulse]

omit [Fintype G] in
private theorem pulse1 : Input (pulse (G:=G) 1) := by
  intro c; simp [pulse]
end

theorem nonzero_block (hb : 0 < β) {p : Param G} (hp : ConstOut p) (hm : Mixed p) :
    ∃ d z : Param G, Input d ∧ fderiv ℝ (fderiv ℝ (loss β)) p d z ≠ 0 := by
  classical
  have hc : (Fintype.card G : ℝ)^2 ≠ 0 := by positivity
  rcases hm with ⟨c,e,hce⟩|⟨c,e,hce⟩
  · refine ⟨pulse 1, out (sep c e), pulse1, ?_⟩
    rw [mixed_hessian hb hp pulse1 (sep_zero c e)]
    apply div_ne_zero _ hc
    have hrow (a : G) :
        (∑ b, -(logistic β (p (0,a) + p (1,b)) *
          (pulse 1 (0,a) + pulse 1 (1,b)) * sep c e (a+b))) =
          -(logistic β (p (0,a) + p (1,0)) * sep c e a) := by
      rw [Finset.sum_eq_single (0:G)]
      · simp [pulse]
      · intro b _ hb'; simp [pulse,hb']
      · simp
    simp_rw [hrow]
    rw [sep_pair c e (fun a => logistic β (p (0,a) + p (1,0)))]
    exact sub_ne_zero.mpr fun h => hce (add_right_cancel ((logistic_strict hb).injective h.symm))
  · refine ⟨pulse 0, out (sep c e), pulse0, ?_⟩
    rw [mixed_hessian hb hp pulse0 (sep_zero c e)]
    apply div_ne_zero _ hc
    rw [Finset.sum_eq_single (0:G)]
    · have h := sep_pair c e (fun b => logistic β (p (0,0) + p (1,b)))
      have hn : logistic β (p (0,0) + p (1,e)) - logistic β (p (0,0) + p (1,c)) ≠ 0 :=
        sub_ne_zero.mpr fun he => hce (add_left_cancel ((logistic_strict hb).injective he.symm))
      rw [← h] at hn
      simpa [pulse] using hn
    · intro a _ ha; simp [pulse,ha]
    · simp

theorem negative_curvature (hb : 0 < β) {p : Param G} (hu : Uniform β p)
    (hm : Mixed p) :
    ∃ r : Param G, fderiv ℝ (fderiv ℝ (loss β)) p r r < 0 := by
  have h := (uniform_iff hb p).mp hu
  obtain ⟨d,z,hd,hm'⟩ := nonzero_block hb h hm
  have hs := (smooth (G:=G) β).contDiffAt (x:=p) |>.isSymmSndFDerivAt (by simp)
  exact negative_of_mixed _ (input_hessian_zero β h hd hd) hm' (hs z d)

omit [AddGroup G] in
private theorem step_tends (p d : Param G) :
    Tendsto (fun t : ℝ => p + t • d) (𝓝 0) (𝓝 p) := by
  simpa using (along p d).continuousAt.tendsto

private theorem nearby_min {p d : Param G} (hp : ConstOut p) (hd : Input d)
    (h : IsLocalMin (loss β) p) :
    ∀ᶠ t : ℝ in 𝓝 0, IsLocalMin (loss β) (p + t • d) := by
  have h' : ∀ᶠ x in 𝓝 p, loss β p ≤ loss β x := h
  filter_upwards [(step_tends p d).eventually h'.eventually_nhds] with t ht
  change ∀ᶠ y in 𝓝 (p + t • d), loss β (p + t • d) ≤ loss β y
  rw [flat_loss β (horizontal hp hd t), ← flat_loss β hp]
  exact ht

theorem mixed_not_min {p : Param G} (hb : 0 < β) (hp : ConstOut p) (hm : Mixed p) :
    ¬ IsLocalMin (loss β) p := by
  intro h
  obtain ⟨d,z,hd,hne⟩ := nonzero_block hb hp hm
  have hv : (fun t : ℝ => fderiv ℝ (loss β) (p+t • d) z) =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [nearby_min hp hd h] with t ht
    rw [ht.fderiv_eq_zero, ContinuousLinearMap.zero_apply]
  exact hne ((second (smooth β) p d z).unique
    ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq hv))

/-- The input-flat family cannot contain any local minimum. Even when
both input vectors are constant, a local minimum would pass to arbitrarily
close, nonconstant-input points on that same flat slice. -/
theorem uniform_not_min [Nontrivial G] {p : Param G} (hb : 0 < β)
    (hu : Uniform β p) : ¬ IsLocalMin (loss β) p := by
  classical
  have hp := (uniform_iff hb p).mp hu
  intro h
  by_cases hm : Mixed p
  · exact mixed_not_min hb hp hm h
  obtain ⟨i,hi⟩ := exists_ne (0:G)
  have he : p (0,0) = p (0,i) := by
    by_contra hn
    exact hm (.inl ⟨0,i,hn⟩)
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,hmin⟩ := (hpos.and ((nearby_min hp pulse0 h).filter_mono
    nhdsWithin_le_nhds)).exists
  refine mixed_not_min hb (horizontal hp pulse0 t) (.inl ⟨0,i,?_⟩) hmin
  simp [pulse,hi,he,ht.ne']

end
end O92

#print axioms O92.nonzero_block
#print axioms O92.negative_curvature
#print axioms O92.uniform_not_min
