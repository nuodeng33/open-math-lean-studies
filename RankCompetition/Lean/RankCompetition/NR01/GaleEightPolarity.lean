module

public import RankCompetition.NR01.GaleEightHeld

/-!
# Signs of the affine functions associated with cuts
-/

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

def polarity (k : Label m) : ℝ := if C.plus k = true then 1 else -1

omit [NeZero n] in
theorem pol_ne (k : Label m) : C.polarity k ≠ 0 := by
  unfold polarity
  split <;> norm_num

omit [NeZero n] in
theorem pol_nn (k : Label m) (j : Fin n) : 0 ≤ C.polarity k * C.atom k (p.H j) := by
  rw [C.atom_eq,value,polarity]
  split
  next h => exact mul_nonneg zero_le_one (div_nonneg (p.h_nn _ _) (C.plus_pos.mp h).le)
  next h =>
    have h' := C.plus_neg.mp (Bool.eq_false_iff.mpr h)
    exact mul_nonneg_of_nonpos_of_nonpos (by norm_num)
      (div_nonpos_of_nonneg_of_nonpos (p.h_nn _ _) h'.le)

omit [NeZero n] in
theorem pol_same (h : C.plus a = C.plus b) (j : Fin n) :
    0 ≤ C.polarity a * C.atom b (p.H j) := by
  rw [show C.polarity a = C.polarity b by simp [polarity,h]]
  exact C.pol_nn b j

omit [NeZero n] in
theorem pol_diff (h : C.plus a ≠ C.plus b) (j : Fin n) :
    C.polarity a * C.atom b (p.H j) ≤ 0 := by
  have he : C.polarity a = -C.polarity b := by
    unfold polarity
    cases ha : C.plus a <;> cases hb : C.plus b <;> simp_all
  rw [he,neg_mul]
  exact neg_nonpos.mpr (C.pol_nn _ _)

def Separates (X Y : Face m) := ∃ f : Fin n → ℝ, AffineWave f ∧ f ≠ 0 ∧
  (∀ j, C.Held X j → f j ≤ 0) ∧ (∀ j, C.Held Y j → 0 ≤ f j)

omit [NeZero n] in
theorem opposite (hs : C.Separates X Y) : C.Separates Y X := by
  obtain ⟨f,⟨a,b,c,hf⟩,hn,hl,hr⟩ := hs
  refine ⟨-f,⟨-a,-b,-c,?_⟩,neg_ne_zero.mpr hn,
    fun j h => neg_nonpos.mpr (hr j h),fun j h => neg_nonneg.mpr (hl j h)⟩
  intro i
  rw [Pi.neg_apply,hf]
  ring

theorem separate_if (hn : Viable n m) (hab : a < b) (hbc : b < c) {r s : ℝ}
    (hq : Descends p (C.triple a b c r s)) {u : ℝ} (hu : u ≠ 0)
    (hl : ∀ j, C.Held X j →
      r*(u*C.atom a (p.H j)) - u*C.atom b (p.H j) + s*(u*C.atom c (p.H j)) ≤ 0)
    (hr : ∀ j, C.Held Y j →
      0 ≤ r*(u*C.atom a (p.H j)) - u*C.atom b (p.H j) + s*(u*C.atom c (p.H j))) :
    C.Separates X Y := by
  let f := signal p (C.triple a b c r s)
  have he (j : Fin n) : u*f j = r*(u*C.atom a (p.H j)) -
      u*C.atom b (p.H j) + s*(u*C.atom c (p.H j)) := by
    simp only [f,signal,triple,LinearMap.add_apply,LinearMap.sub_apply,
      LinearMap.smul_apply,smul_eq_mul]
    ring
  obtain ⟨d,e,g,hf⟩ := hq.wave (by have := hn.size; omega)
  refine ⟨u • f,⟨u*d,u*e,u*g,?_⟩,smul_ne_zero hu (C.triple_ne hn hab hbc r s),?_,?_⟩
  · intro j
    change u * signal p (C.triple a b c r s) j = _
    rw [hf]
    ring
  · intro j hj
    exact (he j).trans_le (hl j hj)
  intro j hj
  exact (hr j hj).trans_eq (he j).symm

end Chart

end RankCompetition.NR01.Gale.Small
