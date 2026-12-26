module

public import RankCompetition.NR01.TransferOutputs

/-! The mixed bilinear identity reconstructs a factorization in
the original model. Any additional response lies at the intersection
of two explicit families of half-spaces. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real Finset
open scoped Classical

namespace RankCompetition.NR01.Transfer.Feedback
open RankCompetition.NR01.Odd Odd.Gon

variable {n r : ℕ} {R : Mirror r} {m h u v : ℝ}

theorem Realizes.factors (hr : Realizes R n) (hn : 3 ≤ n) :
    Factors (slack n) r := by
  have hc : 0 < 4 * cos (theta n) := mul_pos (by norm_num) (Gon.cos_pos hn)
  have hs := hr.2
  have hv := hr.1
  unfold Sides Out at hs
  unfold Vertices Out at hv
  choose a ha using hs
  choose b hb using hv
  refine ⟨fun i k => (|a i k| + a i k)/(4*cos (theta n)),fun k j => |b j k|-b j k,
    fun i k => div_nonneg (by linarith [neg_le_abs (a i k)]) hc.le,
    fun k j => sub_nonneg.mpr (le_abs_self _),?_⟩
  intro i j
  have he := (ha i).cross (hb j)
  calc
    _ = (∑ k, (|a i k| + a i k) * (|b j k| - b j k)) / (4*cos (theta n)) := by
      rw [he,scalar]
      apply (eq_div_iff hc.ne').mpr
      ring
    _ = _ := by rw [Finset.sum_div];exact sum_congr rfl fun _ _ => by ring

theorem realization_iff (hn : 3 ≤ n) :
    Factors (slack n) r ↔ ∃ R : Mirror r, Realizes R n :=
  ⟨of_factors hn,fun ⟨_,h⟩ => h.factors hn⟩

lemma Realizes.vertex_line (hr : Realizes R n) (ho : Out R m h u v) (i : Fin n) :
    cos (ray i)*u + sin (ray i)*v ≤ m+h := by
  have he := ho.bound (hr.1 i)
  linarith

lemma Realizes.side_line (hr : Realizes R n) (hn : 3 ≤ n)
    (ho : Out R m h u v) (i : Fin n) :
    cos (axis i)*u + sin (axis i)*v ≤ cos (theta n)*(m-h) := by
  have he := (hr.2 i).bound ho
  apply (mul_le_mul_iff_right₀ (Gon.cos_pos hn)).mp
  linarith

lemma Out.radius (ho : Out R m h u v) : h^2 + u^2 + v^2 = m^2 :=
  ho.choose_spec.radius

lemma Out.scale (ho : Out R m h u v) {t : ℝ} (ht : 0 ≤ t) :
    Out R (t*m) (t*h) (t*u) (t*v) := by
  obtain ⟨z,hz⟩ := ho
  refine ⟨t • z,?_⟩
  have he : (fun i => |(t • z) i|) = t • (fun i => |z i|) := by
    ext i
    rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg ht]
    rfl
  have hh := congrArg (fun y => t • y) hz
  rw [← map_smul,pack_scale,pack_scale,mul_zero] at hh
  rw [Responds,he]
  exact hh

end RankCompetition.NR01.Transfer.Feedback
