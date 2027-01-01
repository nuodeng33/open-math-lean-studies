import TwinCurveSplit

namespace TwinCurve

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

def ReducedAt (A : Module.End K V) (t : K) : Prop :=
  ∀ (n : ℕ) (v : V), (shift A t ^ n) v = 0 → A v = t • v

theorem shift_pair (A : Module.End K V) (t : K) (p : V × V) :
    shift (doubleMap A) t p = (shift A t p.1,shift A t p.2) := rfl

theorem power_pair (A : Module.End K V) (t : K) (n : ℕ) (p : V × V) :
    (shift (doubleMap A) t ^ n) p =
      ((shift A t ^ n) p.1, (shift A t ^ n) p.2) := by
  induction n with
  | zero => simp only [pow_zero,one_apply_eq_self]
  | succ n ih =>
    rw [pow_succ',pow_succ',mul_apply_eq_comp,ih,shift_pair]
    rfl

theorem reduced_double {A : Module.End K V} {t : K} (ha : ReducedAt A t) :
    ReducedAt (doubleMap A) t := by
  intro n p h
  rw [power_pair] at h
  apply Prod.ext
  · exact ha n p.1 (congrArg Prod.fst h)
  exact ha n p.2 (congrArg Prod.snd h)

theorem annihilates {A : Module.End K V} {t : K} {p : V}
    (he : A p = t • p) (n : ℕ) : (shift A t ^ (n+1)) p = 0 := by
  rw [pow_succ,mul_apply_eq_comp,(ker_iff A t p).mpr he,map_zero]

end TwinCurve
