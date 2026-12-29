module

public import RankCompetition.NR01.GaleEightCuts

/-! Positive linear forms on a selected pair or triple. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Gale.Small

open RankCompetition.NR01.Odd Odd.Gon Transfer

variable {n m : ℕ} [NeZero n] {p : Pair n m}

namespace Chart

variable (C : Chart p) {a b c : Label m} {i j : Fin n} {U X Y : Face m}


def Supported (U : Face m) (q : Form m) :=
  ∀ k, 0 ≤ coef q (C.order k) ∧ (k ∉ U → coef q (C.order k) = 0)

omit [NeZero n] in
theorem supported_atom (a : Label m) :
    C.Supported {a} (C.polarity a • C.atom a) := by
  intro k
  change 0 ≤ C.polarity a * coef (C.atom a) (C.order k) ∧
    (k ∉ ({a} : Face m) → C.polarity a * coef (C.atom a) (C.order k) = 0)
  by_cases h : a = k
  · subst k
    refine ⟨?_,fun h => (h (mem_singleton_self _)).elim⟩
    rw [coef,C.atom_eq,value,Pi.single_eq_same,polarity]
    split
    next he => exact mul_nonneg zero_le_one (div_nonneg zero_le_one (C.plus_pos.mp he).le)
    next he =>
      have hn := C.plus_neg.mp (Bool.eq_false_iff.mpr he)
      exact mul_nonneg_of_nonpos_of_nonpos (by norm_num)
        (div_nonpos_of_nonneg_of_nonpos zero_le_one hn.le)
  rw [C.other_single (C.order.injective.ne h),mul_zero]
  exact ⟨le_rfl,fun _ => rfl⟩

omit [NeZero n] in
theorem Supported.combine {C : Chart p} {q r : Form m} {d : ℝ}
    (hq : C.Supported X q) (hr : C.Supported Y r) (hd : 0 ≤ d)
    (hx : X ⊆ U) (hy : Y ⊆ U) : C.Supported U (d • q + r) := by
  intro k
  change 0 ≤ d * coef q (C.order k) + coef r (C.order k) ∧
    (k ∉ U → d * coef q (C.order k) + coef r (C.order k) = 0)
  refine ⟨add_nonneg (mul_nonneg hd (hq k).1) (hr k).1,?_⟩
  intro hk
  rw [(hq k).2 (mt (@hx k) hk),(hr k).2 (mt (@hy k) hk),mul_zero,add_zero]

omit [NeZero n] in
theorem neg_polarity (h : C.plus a ≠ C.plus b) : C.polarity a = -C.polarity b := by
  unfold polarity
  cases ha : C.plus a <;> cases hb : C.plus b <;> simp_all

theorem supported_spoke (hn : Viable n m) (h : Spoke C.plus C.slope U) :
    ∃ q, Descends p q ∧ signal p q ≠ 0 ∧ C.Supported U q := by
  rcases h with ⟨a,b,hab,he,hop,rfl⟩ | ⟨a,b,c,hab,hbc,_,_,h₁,h₂,rfl⟩
  · refine ⟨C.polarity a • C.chord a b,?_,?_,?_⟩
    · intro z hz
      rw [LinearMap.smul_apply,(C.chord_descends he) z hz,smul_zero]
    · exact smul_ne_zero (C.pol_ne a) (C.chord_ne hn hab)
    have hs := (C.supported_atom a).combine (C.supported_atom b) zero_le_one
      (U := {a,b}) (by simp) (by simp)
    have heq : C.polarity a • C.chord a b =
        (1 : ℝ) • C.polarity a • C.atom a + C.polarity b • C.atom b := by
      apply LinearMap.ext; intro z
      simp only [chord,C.neg_polarity hop.symm,LinearMap.smul_apply,
        LinearMap.sub_apply,LinearMap.add_apply,smul_eq_mul]
      ring
    exact heq.symm ▸ hs
  obtain ⟨r,s,hr,hs,hq⟩ := C.interpolate hab hbc
  refine ⟨C.polarity a • C.triple a b c r s,?_,?_,?_⟩
  · intro z hz
    rw [LinearMap.smul_apply,hq z hz,smul_zero]
  · exact smul_ne_zero (C.pol_ne a) (C.triple_ne hn hab hbc r s)
  have hv := (C.supported_atom a).combine (C.supported_atom b) hr
    (U := {a,b}) (by simp) (by simp)
  have hw := (C.supported_atom c).combine hv hs (U := {a,b,c}) (by simp) (by simp)
  have hc : C.polarity c = C.polarity a := by
    rw [C.neg_polarity h₂.symm,C.neg_polarity h₁.symm,neg_neg]
  have heq : C.polarity a • C.triple a b c r s =
      s • C.polarity c • C.atom c + (r • C.polarity a • C.atom a + C.polarity b • C.atom b) := by
    apply LinearMap.ext; intro z
    simp only [triple,hc,C.neg_polarity h₁.symm,LinearMap.smul_apply,
      LinearMap.sub_apply,LinearMap.add_apply,smul_eq_mul]
    ring
  exact heq.symm ▸ hw

end Chart

end RankCompetition.NR01.Gale.Small
