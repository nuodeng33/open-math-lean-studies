module

public import RankCompetition.NR01.SkewSystem

/-!
The equation has unit outputs with a directed separation inequality. Any rotated sample of a full regular polygon recovers the original factors.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Real
open RankCompetition.NR01.Odd.Gon
open scoped Classical
namespace RankCompetition.NR01.Skew

variable {r n : ℕ} {t : ℝ}

namespace System

def lower (D : System t r) (b : Vec r) : Vec r := D.m + (D.M b - b)
def upper (D : System t r) (b : Vec r) : Vec r := D.m + (D.M b + b)

variable {D : System t r} {b d : Vec r} {z w : ℂ}

lemma Solves.lo (hb : D.Solves b) (k : Fin r) : D.lower b k = |b k| - b k := by
  simp only [lower,Pi.add_apply,Pi.sub_apply,hb.2]
  ring

lemma Solves.hi (hb : D.Solves b) (k : Fin r) : D.upper b k = |b k| + b k := by
  simp only [upper,Pi.add_apply,hb.2]
  ring

lemma Solves.lo_nn (hb : D.Solves b) (k : Fin r) : 0 ≤ D.lower b k := by
  rw [hb.lo]
  exact sub_nonneg.mpr (le_abs_self _)

lemma Solves.hi_nn (hb : D.Solves b) (k : Fin r) : 0 ≤ D.upper b k := by
  rw [hb.hi]
  linarith [neg_le_abs (b k)]

theorem Solves.cross (hb : D.Solves b) (d : Vec r) :
    D.lower b ⬝ᵥ D.upper d = 1 - form t (D.L b) (D.L d) := by
  have hm := D.mass b
  rw [dotProduct_add,hb.1,add_zero] at hm
  unfold lower upper
  rw [add_dotProduct,dotProduct_add,D.unit,D.mass,dotProduct_add,D.law,
    dotProduct_comm _ D.m,dotProduct_sub,hb.1,hm]
  ring

theorem Solves.zero (hb : D.Solves b) : D.lower b ⬝ᵥ D.upper b = 0 := by
  refine sum_eq_zero fun k _ => ?_
  rw [hb.lo,hb.hi,mul_comm,← sq_sub_sq,sq_abs,sub_self]

theorem radius (hz : z ∈ D.Image) : z.re^2 + z.im^2 = 1 := by
  obtain ⟨b,hb,rfl⟩ := hz
  change D.Solves b at hb
  have h := hb.zero
  rw [hb.cross,form_same] at h
  exact (sub_eq_zero.mp h).symm

theorem bound (hz : z ∈ D.Image) (hw : w ∈ D.Image) : form t z w ≤ 1 := by
  obtain ⟨b,hb,rfl⟩ := hz
  obtain ⟨d,hd,rfl⟩ := hw
  change D.Solves b at hb
  change D.Solves d at hd
  rw [← sub_nonneg,← hb.cross]
  exact sum_nonneg fun k _ => mul_nonneg (hb.lo_nn k) (hd.hi_nn k)

theorem of_outputs {D : System (tan (theta n)) r} (hn : 3 ≤ n) (f : Fin n → ℂ)
    (hf : ∀ i, f i ∈ D.Image)
    (he : ∀ i j, form (tan (theta n)) (f i) (f j) =
      form (tan (theta n)) (root i) (root j)) :
    Factors (slack n) r := by
  choose b hb hl using hf
  change ∀ i, D.Solves (b i) at hb
  refine ⟨fun i k => cos (theta n)*D.lower (b i) k,fun k j => D.upper (b j) k,
    fun i k => mul_nonneg (Odd.Gon.cos_pos hn).le ((hb i).lo_nn k),
    fun k j => (hb j).hi_nn k,?_⟩
  intro i j
  rw [slack_form hn,← he,← hl,← hl,← (hb i).cross,dotProduct,mul_sum]
  exact sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm

theorem Fills.factors {D : System (tan (theta n)) r} (hn : 3 ≤ n) (hd : D.Fills n) :
    Factors (slack n) r :=
  of_outputs hn root hd (fun _ _ => rfl)

end System

end RankCompetition.NR01.Skew
