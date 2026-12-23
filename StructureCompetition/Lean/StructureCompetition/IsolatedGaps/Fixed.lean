module

public import StructureCompetition.IsolatedGaps.CleanSlope

/-! The moving low rows and the full final readout test for a fixed quartic slope. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module
open scoped Polynomial
noncomputable section

abbrev B56 (b : ℝ[X]) := b.natDegree ≤ 52 ∧ Off slopeRows b

def residue56 (t : ℝ) (Y : ℝ[X]) (z : ℝ) :=
  cleanSlope t (tail .eight Y z 1)

def slopeFold (b : ℝ[X]) (s : ℝ) := 4 - normSq .eight b + s^2

def fixedSpace (t : ℝ) (b : ℝ[X]) (s : ℝ) :=
  augment (slopeOld t) (header .eight (slopeFold b s) 1+b)

def FixedHit (t : ℝ) (Y : ℝ[X]) := ∃ b, B56 b ∧ ∃ s, Y ∈ fixedSpace t b s

variable {Y b : ℝ[X]} {z g : ℝ} (t : ℝ)

lemma clean_low_rows (p : ℝ[X]) :
    (cleanSlope t p).coeff 3 = p.coeff 3 - t * p.coeff 4 ∧
    (cleanSlope t p).coeff 5 = p.coeff 5 := by
  simp only [cleanSlope,cleanLow,trim,smul_eq_C_mul,clearEarly,
    coeff_sub,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C]
  norm_num

lemma residue_low (Y : ℝ[X]) (z : ℝ) :
    (residue56 t Y z).coeff 3 = Y.coeff 3-t*Y.coeff 4 ∧
    (residue56 t Y z).coeff 5 = Y.coeff 5 := by
  rw [residue56,(clean_low_rows _ _).1,(clean_low_rows _ _).2]
  norm_num [tail,header,Level.degree,Level.height,Level.k,coeff_X_pow]

lemma residue_bare (h : Head .eight Y z 1 g) : B56 (residue56 t Y z) := by
  let u := tail .eight Y z 1
  have hd : u.natDegree ≤ 52 := h.tail_degree
  have ha := slope_bound28 t _ ((slope_rule t).difference u)
  have he := natDegree_sub_le u (u-cleanSlope t u)
  rw [sub_sub_cancel] at he
  exact ⟨he.trans (by omega),(slope_rule t).cleared u⟩

theorem fixed_test (h : Head .eight Y z 1 g) (hb : B56 b) (s : ℝ) :
    Y ∈ fixedSpace t b s ↔ residue56 t Y z = b ∧ slopeFold b s = z := by
  have hq := head_add .eight (slopeFold b s) 1 (b := b) hb.1
  constructor
  · intro hm
    have hv := top_difference (slope_bound28 t) (by decide : 28 < 56) hm h.top hq.top
    have he := coeff_eq_zero_of_natDegree_lt
      ((slope_bound28 t _ hv).trans_lt (by decide : 28 < Level.eight.degree-2))
    rw [coeff_sub,h.2.1,hq.2.1] at he
    have hz := (sub_eq_zero.mp he).symm
    refine ⟨?_,hz⟩
    rw [residue56,(slope_rule t).eq_iff hb.2,tail,← sub_add_eq_sub_sub,← hz]
    exact hv
  rintro ⟨he,hz⟩
  rw [residue56,(slope_rule t).eq_iff hb.2,tail,← sub_add_eq_sub_sub] at he
  rw [fixedSpace,hz]
  simpa only [sub_add_cancel] using
    (augment (slopeOld t) (header .eight z 1+b)).add_mem (old_mem he) (new_mem _ _)

theorem fixed_iff (h : Head .eight Y z 1 g) :
    FixedHit t Y ↔ 4-z ≤ normSq .eight (residue56 t Y z) := by
  constructor
  · rintro ⟨b,hb,s,hm⟩
    obtain ⟨he,hz⟩ := (fixed_test t h hb s).mp hm
    rw [he]
    unfold slopeFold at hz
    linarith [sq_nonneg s]
  intro he
  have hb := residue_bare t h
  refine ⟨_,hb,Real.sqrt (normSq .eight (residue56 t Y z) - (4-z)),(fixed_test _ h hb _).mpr
    ⟨rfl,?_⟩⟩
  rw [slopeFold,Real.sq_sqrt (sub_nonneg.mpr he)]
  ring

end

end StructureCompetition.IsolatedGaps
