module

public import Fourteen.Basic

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace Fourteen

/-! An extra linear equation on three independent rays of a common
two-face propagates to the rest of that face.  The triangular conditions
below make independence and the dimension obstruction explicit. -/

theorem Pattern.zero {p : Fin 14 → Vec} {L : Fin 20 → Form} (h : Pattern p L)
    (f : Fin 20) (i : Fin 14) (hz : onFace f i = true) : L f (p i) = 0 := by
  simpa only [hz, ite_true] using h f i

theorem Pattern.pos {p : Fin 14 → Vec} {L : Fin 20 → Form} (h : Pattern p L)
    (f : Fin 20) (i : Fin 14) (hz : onFace f i = false) : 0 < L f (p i) := by
  simpa [hz] using h f i

theorem triangular_face (a b c d e f : Vec) (A B C D E F : Form)
    (ha : 0 < A a)
    (hb : B a = 0) (hbb : 0 < B b)
    (hc : C a = 0) (hc' : C b = 0) (hcc : 0 < C c)
    (he : E a = 0) (he' : E b = 0) (he'' : E c = 0) (he''' : E d = 0) (hee : 0 < E e)
    (hf : F a = 0) (hf' : F b = 0) (hf'' : F c = 0) (hf''' : F d = 0)
    (hf'''' : F e = 0) (hff : 0 < F f)
    (hd : D a = 0) (hd' : D b = 0) (hd'' : D c = 0) : D d = 0 := by
  by_contra hdd
  have hi : LinearIndependent ℝ (![a, b, c, d, e, f] : Fin 6 → Vec) := by
    apply Fintype.linearIndependent_iff.mpr
    intro g h
    simp [Fin.sum_univ_succ] at h
    have hg5 : g 5 = 0 := by
      have ht := congrArg (fun z => F z) h
      simp only [map_add, map_smul, smul_eq_mul, map_zero, hf, hf', hf'', hf''', hf'''',
        mul_zero, zero_add] at ht
      exact (mul_eq_zero.mp ht).resolve_right hff.ne'
    have hg4 : g 4 = 0 := by
      have ht := congrArg (fun z => E z) h
      simp only [map_add, map_smul, smul_eq_mul, map_zero, he, he', he'', he''', hg5,
        mul_zero, zero_mul, add_zero, zero_add] at ht
      exact (mul_eq_zero.mp ht).resolve_right hee.ne'
    have hg3 : g 3 = 0 := by
      have ht := congrArg (fun z => D z) h
      simp only [map_add, map_smul, smul_eq_mul, map_zero, hd, hd', hd'', hg4, hg5,
        mul_zero, zero_mul, add_zero, zero_add] at ht
      exact (mul_eq_zero.mp ht).resolve_right hdd
    have hg2 : g 2 = 0 := by
      have ht := congrArg (fun z => C z) h
      simp only [map_add, map_smul, smul_eq_mul, map_zero, hc, hc', hg3, hg4, hg5,
        mul_zero, zero_mul, add_zero, zero_add] at ht
      exact (mul_eq_zero.mp ht).resolve_right hcc.ne'
    have hg1 : g 1 = 0 := by
      have ht := congrArg (fun z => B z) h
      simp only [map_add, map_smul, smul_eq_mul, map_zero, hb, hg2, hg3, hg4, hg5,
        mul_zero, zero_mul, add_zero, zero_add] at ht
      exact (mul_eq_zero.mp ht).resolve_right hbb.ne'
    have hg0 : g 0 = 0 := by
      have ht := congrArg (fun z => A z) h
      simp only [map_add, map_smul, smul_eq_mul, map_zero, hg1, hg2, hg3, hg4, hg5,
        zero_mul, add_zero] at ht
      exact (mul_eq_zero.mp ht).resolve_right ha.ne'
    intro i
    fin_cases i <;> assumption
  have hn := hi.fintype_card_le_finrank
  simp [Vec] at hn

end Fourteen
