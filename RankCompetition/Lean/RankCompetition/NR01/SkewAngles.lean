module

public import RankCompetition.NR01.SkewOutputs

/-!
The output angles have a uniform separation even before prescribing the regular vertices.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Real
open RankCompetition.NR01.Odd.Gon
open scoped Classical
namespace RankCompetition.NR01.Skew

def phase (x : ℝ) := Complex.exp ((x:ℂ)*Complex.I)

@[simp] lemma phase_re (x : ℝ) : (phase x).re = cos x := by simp [phase]
@[simp] lemma phase_im (x : ℝ) : (phase x).im = sin x := by simp [phase]

lemma phase_full (x : ℝ) : phase (x+2*π) = phase x := by
  apply Complex.ext <;> simp

theorem form_phase (t x y : ℝ) :
    form t (phase x) (phase y) = cos (y-x) + t*sin (y-x) := by
  rw [form,phase_re,phase_im,phase_re,phase_im,cos_sub,sin_sub]
  ring

variable {n r : ℕ} {D : System (tan (theta n)) r} {x y : ℝ}

theorem gap (hn : 3 ≤ n) (hx : phase x ∈ D.Image) (hy : phase y ∈ D.Image)
    (hxy : x < y) : 2 * theta n ≤ y-x := by
  have h := System.bound hx hy
  have hc := Odd.Gon.cos_pos hn
  rw [form_phase,tan_eq_sin_div_cos] at h
  have hh : cos ((y-x) - theta n) ≤ cos (theta n) := by
    rw [cos_sub]
    field_simp at h
    linarith
  by_contra! he
  have hb : |(y-x) - theta n| < theta n := abs_lt.mpr ⟨by linarith,by linarith⟩
  have hp := Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _)
    (show theta n ≤ π by linarith [theta_lt hn,pi_pos]) hb
  rw [cos_abs] at hp
  exact hh.not_gt hp

lemma phase_arg {t : ℝ} {R : System t r} {z : ℂ} (hz : z ∈ R.Image) :
    phase z.arg = z := by
  have h := System.radius hz
  have hs := Complex.normSq_eq_norm_sq z
  rw [Complex.normSq_apply] at hs
  have hn : ‖z‖ = 1 := by nlinarith [norm_nonneg z]
  simpa [hn,phase] using Complex.norm_mul_exp_arg_mul_I z

def System.Many {t : ℝ} (R : System t r) (k : ℕ) : Prop :=
  ∃ f : Fin k → ℂ, Function.Injective f ∧ ∀ i, f i ∈ R.Image

theorem arrange {t : ℝ} {R : System t r} {k : ℕ} (hm : R.Many k) :
    ∃ f : Fin k ↪o ℝ, ∀ i, -π < f i ∧ f i ≤ π ∧ phase (f i) ∈ R.Image := by
  obtain ⟨u,hu,hw⟩ := hm
  let y := fun i => (u i).arg
  have hi : Function.Injective y := by
    intro i j h
    apply hu
    rw [← phase_arg (hw i),← phase_arg (hw j)]
    exact congrArg phase h
  let s := Finset.univ.image y
  have hc : s.card = k := (Finset.card_image_of_injective _ hi).trans
    (by rw [card_univ,Fintype.card_fin])
  refine ⟨s.orderEmbOfFin hc,fun i => ?_⟩
  obtain ⟨j,_,he⟩ := mem_image.mp (s.orderEmbOfFin_mem hc i)
  rw [← he]
  exact ⟨Complex.neg_pi_lt_arg _,Complex.arg_le_pi _,
    by unfold y; rw [phase_arg (hw j)]; exact hw j⟩

end RankCompetition.NR01.Skew
