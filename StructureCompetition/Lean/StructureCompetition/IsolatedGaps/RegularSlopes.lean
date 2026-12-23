module

public import StructureCompetition.IsolatedGaps.Fixed

/-! Regular slope folds and simultaneous failure bounds for the three low coordinates. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module
open scoped Polynomial
noncomputable section

def RegularHit (t : ℝ) (Y : ℝ[X]) :=
  ∃ b, B56 b ∧ ∃ s : ℝ, s ≠ 0 ∧ Y ∈ fixedSpace t b s

lemma slope_derivative (b : ℝ[X]) (s : ℝ) :
    HasDerivAt (slopeFold b) (2*s) s := by
  change HasDerivAt (fun x : ℝ => 4 - normSq .eight b + x^2) (2*s) s
  convert (((hasDerivAt_id' s).pow 2).const_add (4-normSq .eight b)) using 1
  norm_num

variable {Y : ℝ[X]} {z g a b : ℝ}

theorem regular_iff (t : ℝ) (h : Head .eight Y z 1 g) :
    RegularHit t Y ↔ 4-z < normSq .eight (residue56 t Y z) := by
  constructor
  · rintro ⟨p,hp,s,hs,hm⟩
    obtain ⟨he,hz⟩ := (fixed_test t h hp s).mp hm
    rw [he]
    unfold slopeFold at hz
    linarith [sq_pos_of_ne_zero hs]
  intro he
  have hb := residue_bare t h
  refine ⟨_,hb,_,(Real.sqrt_pos.mpr (sub_pos.mpr he)).ne',(fixed_test _ h hb _).mpr ⟨rfl,?_⟩⟩
  rw [slopeFold,Real.sq_sqrt (sub_nonneg.mpr he.le)]
  ring

lemma low_bound (h : Head .eight Y z 1 g) (ha : ¬RegularHit a Y) :
    |Y.coeff 3-a*Y.coeff 4| ≤ Real.sqrt (4-z) ∧ |Y.coeff 5| ≤ Real.sqrt (4-z) := by
  rw [regular_iff _ h,not_lt] at ha
  have hc (j : ℕ) (hj : j < Level.eight.degree-3) :
      |(residue56 a Y z).coeff j| ≤ Real.sqrt (4-z) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt ((normSq_row _ _ hj).trans ha)
  rw [← (residue_low a Y z).1,← (residue_low a Y z).2]
  exact ⟨hc 3 (by decide),hc 5 (by decide)⟩

theorem two_failures (h : Head .eight Y z 1 g) (ha : ¬RegularHit a Y)
    (hb : ¬RegularHit b Y) (hd : a ≠ b) :
    let r := Real.sqrt (4-z)
    |Y.coeff 5| ≤ r ∧ |Y.coeff 4| ≤ 2*r / |b-a| ∧
      |Y.coeff 3| ≤ r+|a| * (2*r / |b-a|) := by
  dsimp only
  obtain ⟨h₁,h₅⟩ := low_bound h ha
  have h₂ := (low_bound h hb).1
  have h₄ : |Y.coeff 4| ≤ 2*Real.sqrt (4-z) / |b-a| := by
    rw [le_div_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hd.symm)),← abs_mul]
    rw [show Y.coeff 4*(b-a) = (Y.coeff 3-a*Y.coeff 4)-(Y.coeff 3-b*Y.coeff 4) by ring]
    exact (abs_sub ..).trans (by linarith)
  refine ⟨h₅,h₄,?_⟩
  have h₃ := abs_add_le (Y.coeff 3-a*Y.coeff 4) (a*Y.coeff 4)
  rw [sub_add_cancel,abs_mul] at h₃
  exact h₃.trans (add_le_add h₁ (mul_le_mul_of_nonneg_left h₄ (abs_nonneg _)))

end

end StructureCompetition.IsolatedGaps
