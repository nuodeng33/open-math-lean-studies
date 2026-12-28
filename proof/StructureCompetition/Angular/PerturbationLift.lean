module
public import StructureCompetition.Angular.DegreeThresholdWitness

/-! ANGULAR §4: controlled relative argument for homogeneous perturbations.
A right-half-plane quotient supplies a continuous preferred argument,
and comparison with the analytic polynomial lift preserves its winding. -/
@[expose] public section
namespace StructureCompetition.Angular
open Real Set Filter Topology
noncomputable section
variable {d : ℕ} {f g : ℂ → ℂ} {φ : ℝ → ℝ}

theorem Planar.ray_periodic (hg : Planar d g) (hd : Even d) :
    Function.Periodic (fun t => g (ray t)) π := by
  intro t
  change g (ray (t+π)) = g (ray t)
  rw [ray_half,←neg_one_smul ℝ (ray t),hg.scale,hd.neg_one_pow,one_smul]

theorem Lift.relative_open_amplitude (h : Lift f φ 0) (hf : Planar d f)
    (hg : Planar d g) (hd : 0<d) (ev : Even d)
    (pos : ∀ t, 0<(g (ray t)/f (ray t)).re) {a b : ℝ}
    (diff : φ a-φ b=2*π)
    (rise : 0<(g (ray a)/f (ray a)).im) (fall : (g (ray b)/f (ray b)).im<0) :
    ∃ ψ, MapData d g ψ 0 ∧ 2*π < amplitude ψ := by
  let R := fun t => g (ray t)/f (ray t)
  have rp (t) : 0<(R t).re := pos t
  have rr (t) : R t ≠ 0 := by intro hz;simpa [hz] using rp t
  have hr : RegularRays g := by intro t hz;exact rr t (by simp [R,hz])
  have cr : Continuous R := (hg.continuous.comp ray_continuous).div
    (hf.continuous.comp ray_continuous) h.regular
  have ca : Continuous (fun t => (R t).arg) :=
    continuous_iff_continuousAt.mpr fun t => (Complex.continuousAt_arg
      (Complex.mem_slitPlane_iff.mpr (Or.inl (rp t)))).comp (cr.continuousAt)
  let ψ := fun t => φ t + (R t).arg
  have cp : Continuous ψ := h.continuous.add ca
  have pv : ∀ t, directed (g (ray t)) (ψ t) := by
    intro t
    have w := (h.value t).mul (show directed (R t) (R t).arg from (ray_arg _).symm)
    rwa [show f (ray t)*R t=g (ray t) by dsimp [R];field_simp [h.regular t]] at w
  have per : Function.Periodic ψ π := by
    intro t
    dsimp only [ψ,R]
    rw [h.periodic t, show g (ray (t+π))=g (ray t) from hg.ray_periodic ev t,
      show f (ray (t+π))=f (ray t) from hf.ray_periodic ev t]
  obtain ⟨θ,p,q,_,hl⟩ := hg.lift hr
  obtain ⟨k,hk⟩ := hl.shift cp pv
  have zturn : (p:ℤ)-q=0 := by
    have hi := hk (0+π)
    rw [per 0,hl.half,hk 0] at hi
    have he : (((p:ℤ)-q:ℤ):ℝ)*π = 0 := by linarith only [hi]
    exact_mod_cast (mul_eq_zero.mp he).resolve_right pi_pos.ne'
  rw [zturn] at hl
  have posarg : 0 < (R a).arg := by
    refine lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr rise.le) ?_
    intro hz; exact rise.ne' (Complex.arg_eq_zero_iff.mp hz.symm).2
  have negarg : (R b).arg<0 := Complex.arg_neg_iff.mpr fall
  have high : 2*π < θ a-θ b := by
    have hx := hk a;have hy := hk b
    dsimp only [ψ] at hx hy
    linarith only [hx,hy,rise,posarg,negarg,diff]
  have amp : 2*π<amplitude θ := by
    unfold amplitude;linarith only [high,(hl.bounds a).2,(hl.bounds b).1]
  exact ⟨θ,⟨hl,hg,hd,(hl.zero_winding_iff hg hd).2 amp.le⟩,amp⟩

#print axioms Lift.relative_open_amplitude
end
end StructureCompetition.Angular
