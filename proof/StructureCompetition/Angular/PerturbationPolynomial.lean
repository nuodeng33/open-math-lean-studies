module
public import StructureCompetition.Angular.PerturbationLift

/-! Explicit coefficient-line deformation of ANGULAR §4. -/
@[expose] public section
namespace StructureCompetition.Angular
open Real Set Filter Topology
noncomputable section

def projDot (a : ℝ) (z : ℂ) : ℝ := cos a*z.re + sin a*z.im

theorem projDot_ray (a t : ℝ) : projDot a (ray t)=cos (a-t) := by
  rw [projDot,ray_re,ray_im,Real.cos_sub]

theorem projDot_planar (a : ℝ) : Planar 1 (fun z => (projDot a z : ℂ)) := by
  have h1 := Planar.at_column (j:=0) 1 ((cos a : ℝ):ℂ) (by decide)
  have h2 := Planar.at_column (j:=1) 1 ((sin a : ℝ):ℂ) (by decide)
  simpa [projDot] using h1.add h2

def angularBump (j : ℕ) (a b θ : ℝ) (z : ℂ) : ℂ :=
  (Complex.I*ray θ) * (((projDot a z)^2-(projDot b z)^2:ℝ):ℂ) * normQuad z^j

theorem angularBump_planar (j : ℕ) (a b θ : ℝ) :
    Planar (2+2*j) (angularBump j a b θ) := by
  have square (u : ℝ) : Planar 2 (fun z => ((projDot u z)^2:ℝ)) := by
    simpa [pow_two] using (projDot_planar u).coordinate_mul (projDot_planar u)
  have h : Planar 2 (fun z => (((projDot a z)^2-(projDot b z)^2:ℝ):ℂ)) := by
    simpa [sub_eq_add_neg] using (square a).add ((square b).postmul (-1))
  obtain ⟨g,hg,he,_⟩ := (h.postmul (Complex.I*ray θ)).radial_extend j
  convert hg using 1
  funext z;rw [he,angularBump];ring

theorem angularBump_ray (j : ℕ) (a b θ t : ℝ) :
    angularBump j a b θ (ray t) =
      (Complex.I*ray θ) * ((cos (a-t)^2-cos (b-t)^2:ℝ):ℂ) := by
  simp [angularBump,projDot_ray,normQuad_unit]

theorem angularBump_norm (j : ℕ) (a b θ t : ℝ) : ‖angularBump j a b θ (ray t)‖ ≤ 1 := by
  rw [angularBump_ray,norm_mul,norm_mul,Complex.norm_I,ray_norm,one_mul,one_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_le]
  have h (u : ℝ) : cos u^2≤1 := by linarith only [Real.sin_sq_add_cos_sq u,sq_nonneg (sin u)]
  constructor <;> linarith only [h (a-t),h (b-t),sq_nonneg (cos (a-t)),sq_nonneg (cos (b-t))]

theorem small_quotient_right {u v : ℂ} (h : ‖v‖<‖u‖) : 0<((u+v)/u).re := by
  have hn := (norm_nonneg v).trans_lt h
  have hz : u≠0 := norm_pos_iff.mp hn
  have hd : ‖v/u‖<1 := by rwa [norm_div,div_lt_one hn]
  rw [add_div,div_self hz,Complex.add_re,Complex.one_re]
  linarith only [(abs_le.mp (Complex.abs_re_le_norm (v/u))).1,hd]

theorem bump_endpoint_ratio {f : ℂ → ℂ} {α t θ X ε : ℝ}
    (hf : directed (f (ray t)) α) (ne : f (ray t)≠0) (he : ray θ = ray α) :
    ((f (ray t)+(ε:ℂ)*(Complex.I*ray θ)*(X:ℂ))/f (ray t)).im = ε*X/‖f (ray t)‖ := by
  have hp := norm_ne_zero_iff.mpr ne
  have hf' : f (ray t) = (‖f (ray t)‖:ℂ) * ray α := by
    simpa only [directed,Complex.real_smul] using hf
  have e : (f (ray t)+(ε:ℂ)*(Complex.I*ray θ)*(X:ℂ))/f (ray t) =
      1 + ((ε*X/‖f (ray t)‖:ℝ):ℂ)*Complex.I := by
    rw [add_div,div_self ne,he,Complex.ofReal_div,Complex.ofReal_mul]
    congr 1
    apply (div_eq_iff ne).2
    conv_rhs => rhs; rw [hf']
    field_simp [Complex.ofReal_ne_zero.mpr hp]
  rw [e]; simp

#print axioms angularBump_planar
#print axioms angularBump_norm
#print axioms bump_endpoint_ratio
end
end StructureCompetition.Angular
