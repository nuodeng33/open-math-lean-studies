import KSFinalCompensation

namespace KSFinal
noncomputable section

variable {K X I : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup X] [Module K X]


namespace Energy
variable (G : Energy K X) (u v : X) (P L : Module.End K X) (d : K)

/-- Two orthogonal directions of squared length 64 and a line correction.
    P is the fixed target. P+L is the easier orthogonal projection. -/
structure Oblique : Prop where
  nz : d ≠ 0
  uu : G.sq u = 64
  vv : G.sq v = 64
  uv : G.B u v = 0
  total : G.orthogonal (P+L)
  first : ∀ x, G.B u ((P+L) x) = G.B u x
  second : ∀ x, G.B v ((P+L) x) = G.B v x
  line : ∀ x, L x = ((G.B u x + d * G.B v x)/128) • u +
    ((d⁻¹ * G.B u x + G.B v x)/128) • v

def factor (d : K) := max |d| |d|⁻¹

def separates (A : Module.End K X) : Prop := G.B v (A u) = 0 ∧ G.B u (A v) = 0

theorem factor_ge (hd : d ≠ 0) : 1 ≤ factor d := by
  have h := abs_pos.mpr hd
  rcases le_total 1 |d| with h1|h1
  · exact le_trans h1 (le_max_left _ _)
  · apply le_trans _ (le_max_right _ _)
    rw [le_inv_comm₀ zero_lt_one h,inv_one]
    exact h1

variable {G u v P L d} (h : G.Oblique u v P L d)
include h

theorem Oblique.bessel (x : X) :
    (G.B u x)^2 + (G.B v x)^2 ≤ 64 * G.sq x := by
  have hp := G.nonneg (x - ((G.B u x/64) • u + (G.B v x/64) • v))
  rw [G.sq_sub,G.sq_add,G.sq_smul,G.sq_smul,h.uu,h.vv,map_add,map_smul,map_smul,
    smul_eq_mul,smul_eq_mul,G.symm x u,G.symm x v,map_smul,map_smul,LinearMap.smul_apply,
    h.uv,smul_zero,smul_zero] at hp
  linarith

theorem Oblique.cross_u : G.B v (P u) = -32 * d⁻¹ := by
  have ht := h.second u
  have hu : G.B u u = 64 := h.uu
  rw [LinearMap.add_apply,map_add,h.line,map_add,map_smul,map_smul,G.symm v u,
     h.uv,hu,smul_eq_mul,smul_eq_mul,show G.B v v = 64 from h.vv] at ht
  linarith

theorem Oblique.cross_v : G.B u (P v) = -32 * d := by
  have ht := h.first v
  have hv : G.B v v = 64 := h.vv
  rw [LinearMap.add_apply,map_add,h.line,map_add,map_smul,map_smul,h.uv,
     hv,smul_eq_mul,smul_eq_mul,show G.B u u = 64 from h.uu] at ht
  linarith

end Energy

end
end KSFinal
