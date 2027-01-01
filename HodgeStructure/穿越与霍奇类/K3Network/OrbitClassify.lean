import OrbitPencil

/-! Degree at most h cubed separates simultaneous similarity classes
    over an arbitrary field, with no semisimplicity requirement. -/

open Matrix MvPolynomial

namespace KSOrbit

variable {S H K : Type} [Field K] [Fintype H] [DecidableEq H]

def locus (a : S × H × H → K) : Set (S × H × H → K) :=
  { b | represents a b }

theorem origin (a : S × H × H → K) : a ∈ locus a := by
  refine ⟨1, ?_, ?_⟩
  · rw [det_one]
    exact one_ne_zero
  · intro s
    rw [Matrix.mul_one, Matrix.one_mul]

theorem reverse {a b : S × H × H → K} (h : represents a b) : represents b a := by
  obtain ⟨g,hg,hw⟩ := h
  have hu := isUnit_iff_ne_zero.mpr hg
  refine ⟨g⁻¹, ?_, ?_⟩
  · intro hz
    have he := Matrix.det_nonsing_inv_mul_det g hu
    rw [hz,zero_mul] at he
    exact zero_ne_one he
  · intro s
    have e := congrArg (fun Z => g⁻¹ * Z * g⁻¹) (hw s)
    simp only [Matrix.nonsing_inv_mul_cancel_left _ _ hu,
      Matrix.mul_nonsing_inv_cancel_right _ _ hu,
      ← Matrix.mul_assoc g⁻¹ (slice b s) g] at e
    exact e.symm

theorem compose {a b c : S × H × H → K}
    (h : represents a b) (h' : represents b c) : represents a c := by
  obtain ⟨g,hg,hw⟩ := h
  obtain ⟨u,hu,hw'⟩ := h'
  refine ⟨u * g,?_,?_⟩
  · rw [det_mul]
    exact mul_ne_zero hu hg
  · intro s
    rw [← Matrix.mul_assoc, hw', Matrix.mul_assoc, hw, Matrix.mul_assoc]

variable [Nonempty H] [Fintype S] [DecidableEq S]

/-- Vanishing tests through total degree h cubed classify any two
    h-dimensional representations of a finitely generated free algebra. -/
theorem classify (a b : S × H × H → K) :
    SameEquations (locus a) (locus b) (Fintype.card H ^ 3) ↔ represents a b := by
  constructor
  · intro h
    let x := fun p : H × H => (1 : Matrix H H K) p.1 p.2
    have hx : (square x).det ≠ 0 := by
      change (1 : Matrix H H K).det ≠ 0
      rw [det_one]
      exact one_ne_zero
    obtain ⟨c, hc, v, hv, hdet⟩ := transport (locus a) (locus b) h
      (pencil a) (pencil_degree a) a (origin a) x (pencil_identity a) hx
      (fun y hy => pencil_move a y hy)
    refine compose (b := c) ⟨square v, hdet, ?_⟩ (reverse hc)
    intro s
    have he := pencil_formula a c v s
    rw [hv] at he
    exact sub_eq_zero.mp he.symm
  · intro h
    have hs : locus a = locus b := by
      ext c
      exact ⟨fun hc => compose (reverse h) hc, fun hc => compose h hc⟩
    rw [hs]
    exact fun _ _ => Iff.rfl

end KSOrbit