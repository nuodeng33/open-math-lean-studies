import IsoInvariantSO
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.Fintype.BigOperators

namespace IsoInvariant

open Equiv Finset

variable {K I : Type*} [Field K]

def coord (x : X K) : Label → K
  | none => x.1
  | some a => x.2 a

theorem expand_vec (x : X K) : ∑ l : Label, coord x l • vec K l = x := by
  rw [Fintype.sum_option]
  apply Prod.ext
  · simp [coord, vec, Prod.fst_sum]
  ext j
  simp [coord, vec, unitVec, Prod.snd_sum, Pi.single_apply, Finset.sum_apply]

variable [Fintype I]

theorem coeff_zero {F : Form K I} (h : ∀ w, coeff F w = 0) : F = 0 := by
  classical
  ext z
  have hz : (fun i => ∑ l : Label, coord (z i) l • vec K l) = z :=
    funext fun i => expand_vec (z i)
  rw [← hz, F.map_sum (fun i l => coord (z i) l • vec K l)]
  apply sum_eq_zero
  intro w _
  rw [F.map_smul_univ]
  exact smul_eq_zero_of_right _ (h w)

def palette (w : I → Label) : Finset Label := univ.image w

def fiber (w : I → Label) (a : Axis) : Finset I := univ.filter fun i => w i = some a

theorem spare (hc : Fintype.card I ≤ 20) (w : I → Label) :
    ∃ b : Axis, ∀ i, w i ≠ some b := by
  by_contra! hyp
  have hs : (univ.image (some : Axis → Label)) ⊆ palette w := by
    intro l hl
    obtain ⟨a, _, rfl⟩ := mem_image.mp hl
    obtain ⟨i, hi⟩ := hyp a
    exact mem_image.mpr ⟨i, mem_univ i, hi⟩
  have hh := (card_le_card hs).trans (card_image_le (s := univ) (f := w))
  rw [card_image_of_injective _ (show Function.Injective (some : Axis → Label) from fun _ _ h => Option.some.inj h), card_univ, card_univ] at hh
  change 21 ≤ Fintype.card I at hh
  omega

def recolor (σ : Perm Axis) (w : I → Label) : I → Label :=
  fun i => (w i).map σ

def axisSign (K : Type*) [Field K] (w : I → Label) (b : Axis) : K :=
  ∏ i, if w i = some b then (-1 : K) else 1

theorem quarter_coeff {F : Form K I} (h : SOFixed F) (w : I → Label)
    {a b : Axis} (hab : a ≠ b) :
    axisSign K w b * coeff F (recolor (swap a b) w) = coeff F w := by
  have H := plane_fixed h hab (t := (1 : K)) (c := -1) (by ring) (fun i => vec K (w i))
  simp_rw [quarter_word K hab] at H
  rw [F.map_smul_univ] at H
  simpa only [RingHom.id_apply, smul_eq_mul, axisSign, coeff, recolor] using H

theorem axisSign_spare (K : Type*) [Field K] {w : I → Label} {a : Axis}
    (ha : ∀ i, w i ≠ some a) : axisSign K w a = 1 := by
  simp [axisSign, ha]

theorem axisSign_of_coeff {F : Form K I} (h : SOFixed F) (hc : Fintype.card I ≤ 20)
    {w : I → Label} (hn : coeff F w ≠ 0) (b : Axis) : axisSign K w b = 1 := by
  obtain ⟨a, ha⟩ := spare hc w
  by_cases hab : a = b
  · subst b
    exact axisSign_spare K ha
  have hturn := quarter_coeff h (recolor (swap a b) w) hab
  have hmiss : ∀ i, recolor (swap a b) w i ≠ some b := by
    intro i
    have hi := ha i
    unfold recolor
    cases e : w i with
    | none => simp
    | some j =>
      intro hj
      have eq := (swap a b).injective ((Option.some.inj hj).trans (swap_apply_left a b).symm)
      exact hi (e.trans (congrArg some eq))
  have hid : recolor (swap a b) (recolor (swap a b) w) = w := by
    funext i
    unfold recolor
    cases w i <;> simp
  rw [axisSign_spare K hmiss, one_mul, hid] at hturn
  have hq := quarter_coeff h w hab
  rw [← hturn] at hq
  exact mul_right_cancel₀ hn (hq.trans (one_mul _).symm)

theorem swap_coeff {F : Form K I} (h : SOFixed F) (hc : Fintype.card I ≤ 20)
    (w : I → Label) {a b : Axis} (hab : a ≠ b) :
    coeff F (recolor (swap a b) w) = coeff F w := by
  have H := quarter_coeff h w hab
  by_cases hn : coeff F w = 0
  · rw [hn] at H ⊢
    have hs : axisSign K w b ≠ 0 := by
      apply prod_ne_zero_iff.mpr
      intro i _
      split <;> simp
    exact (mul_eq_zero.mp H).resolve_left hs
  rw [axisSign_of_coeff h hc hn, one_mul] at H
  exact H

theorem perm_coeff {F : Form K I} (h : SOFixed F) (hc : Fintype.card I ≤ 20)
    (w : I → Label) (σ : Perm Axis) : coeff F (recolor σ w) = coeff F w := by
  induction σ using Perm.swap_induction_on with
  | one =>
    have he : recolor (1 : Perm Axis) w = w := by
      funext i
      unfold recolor
      cases w i <;> rfl
    rw [he]
  | swap_mul σ a b hab ih =>
    have he : recolor (swap a b * σ) w = recolor (swap a b) (recolor σ w) := by
      funext i
      unfold recolor
      cases w i <;> rfl
    rw [he, swap_coeff h hc _ hab, ih]

end IsoInvariant
