module

public import StructureCompetition.PencilSelection.ShiftRoot

/-!
# The two low directions modulo the prefix

PENCIL-SELECTION.md (3). The products L*H and the reduced square
of L lie in V. Keeping the normalization of the projected entries
makes independence a two by two calculation.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

def Chart.cross (D : Chart) (P : Prefix) : ℝ[X] :=
  P.H + C D.r * P.L + C D.beta.1 * X^2 + C D.beta.2 * X

def Chart.weight (D : Chart) (P : Prefix) (τ a : ℝ) := D.alpha P a / (a-τ)^3

def Chart.ratio (D : Chart) (P : Prefix) (a : ℝ) := D.j P a / D.alpha P a

def Chart.ray (D : Chart) (P : Prefix) (τ a : ℝ) : ℝ[X] :=
  correct P (D.weight P τ a • D.beta) (D.weight P τ a*(D.ratio P a-P.h*D.r))

variable {D : Chart} {P : Prefix} {a b τ : ℝ}

theorem GoodRoot.weight_ne (h : GoodRoot D P a) (hd : a-τ ≠ 0) :
    D.weight P τ a ≠ 0 :=
  div_ne_zero h.alpha (pow_ne_zero _ hd)

theorem GoodRoot.beta_ne (h : GoodRoot D P a) : D.beta ≠ 0 := by
  intro hz
  have hc := h.det
  simp [Chart.det,hz,wedge] at hc

theorem ray_mem (D : Chart) (P : Prefix) (τ a : ℝ) :
    D.ray P τ a ∈ P.D := correct_mem _ _ _

theorem GoodRoot.ray_not_old (h : GoodRoot D P a) (hd : a-τ ≠ 0) :
    D.ray P τ a ∉ P.V := by
  intro he
  have hz := (correct_zero he).1
  exact h.beta_ne ((smul_eq_zero.mp hz).resolve_left (h.weight_ne hd))

theorem low_ray_identity (D : Chart) (P : Prefix) (q : ℝ) (hh : P.h ≠ 0) :
    correct P D.beta (q-P.h*D.r) +
      C (1/2 : ℝ) * P.L * (D.cross P-C (q/P.h)*P.L) =
      C (1/2 : ℝ) * P.T + C ((1/2 : ℝ)*(D.r-q/P.h)) * P.reduceL := by
  simp only [correct,Prefix.displacement]
  have hc (x y : ℝ) :
      -(x+y/P.h*(q-P.h*D.r))/2 = 1/2*((D.r-q/P.h)*y-x) := by
    field_simp
    ring
  have hw : -(q-P.h*D.r)/2 = 1/2*((D.r-q/P.h)*P.h) := by
    field_simp
    ring
  rw [hc,hc,hw]
  simp only [Prefix.low,Chart.cross,Prefix.T,Prefix.reduceL,map_mul,map_sub]
  ring

theorem ray_modulo (D : Chart) (P : Prefix) (τ a : ℝ) (hh : P.h ≠ 0) :
    D.ray P τ a - C (-(D.alpha P a)/(2*(a-τ)^3)) * P.L *
      (D.cross P-C (D.j P a/(P.h*D.alpha P a))*P.L) ∈ P.V := by
  rw [Chart.ray,correct_scale,
    show -(D.alpha P a)/(2*(a-τ)^3) = -(D.weight P τ a*(1/2)) by
      unfold Chart.weight
      rw [div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv,mul_inv]
      ring,
    show D.j P a/(P.h*D.alpha P a) = D.ratio P a/P.h by
      rw [Chart.ratio,div_eq_mul_inv,mul_inv,div_eq_mul_inv,div_eq_mul_inv]
      ring]
  have he := congrArg (fun p : ℝ[X] => C (D.weight P τ a)*p)
    (low_ray_identity D P (D.ratio P a) hh)
  simp only [map_neg,map_mul,neg_mul,sub_neg_eq_add,mul_assoc] at he ⊢
  rw [← mul_add,he]
  exact mul_C_mem _ (P.V.add_mem (mul_C_mem _ (new_mem _ _))
    (mul_C_mem _ (mul_C_mem _ (old_mem (L_reduction P)))))

theorem independent_rays (ha : GoodRoot D P a) (hb : GoodRoot D P b)
    (hd : a-τ ≠ 0) (he : b-τ ≠ 0) (hne : D.ratio P a ≠ D.ratio P b)
    {x y : ℝ} (h : C x*D.ray P τ a + C y*D.ray P τ b ∈ P.V) :
    x = 0 ∧ y = 0 := by
  rw [Chart.ray,Chart.ray,← correct_scale,← correct_scale,← correct_add,
    smul_smul,smul_smul,← add_smul] at h
  obtain ⟨ht,hv⟩ := correct_zero h
  have hs := (smul_eq_zero.mp ht).resolve_right ha.beta_ne
  have hv' : (x * D.weight P τ a)*(D.ratio P a-D.ratio P b) = 0 := by
    linear_combination hv - (D.ratio P b-P.h*D.r)*hs
  have hx := (mul_eq_zero.mp ((mul_eq_zero.mp hv').resolve_right
    (sub_ne_zero.mpr hne))).resolve_right (ha.weight_ne hd)
  rw [hx,zero_mul,zero_add] at hs
  exact ⟨hx,(mul_eq_zero.mp hs).resolve_right (hb.weight_ne he)⟩

end
end StructureCompetition.PencilSelection
