import Mathlib.Tactic

namespace MF25.BalancedSigmaAngular

def horner {R : Type*} [CommRing R] (x : R) : List ℤ → R
  | [] => 0
  | a :: rest => (a : R) + x * horner x rest

structure Certificate where
  f : List ℤ
  g : List ℤ
  h : List ℤ
  a : List ℤ
  b : List ℤ
  c : List ℤ
  d : List ℤ

def identity (C : Certificate) {R : Type*} [CommRing R] (x : R) : Prop :=
  horner x C.a * horner x C.f + horner x C.b * horner x C.g +
    horner x C.c * horner x C.h = 1 + 8101 * horner x C.d

theorem excludes {K : Type*} [Field K] (C : Certificate) (x : K)
    (cert : identity C x) (hprime : (8101 : K) = 0) :
    ¬ (horner x C.f = 0 ∧ horner x C.g = 0 ∧ horner x C.h = 0) := by
  rintro ⟨hf,hg,hh⟩
  simp [identity,hf,hg,hh,hprime] at cert

theorem tangent_roots {K : Type*} [Field K] (x : K) (hp : (8101 : K) = 0)
    (h : x^3 * (716*x^2+405)^19=0) :
    x=0 ∨ x=(2965:K) ∨ x=-(2965:K) := by
  rcases mul_eq_zero.mp h with h | h
  · exact Or.inl (pow_eq_zero h)
  · right
    have hu : (716:K) ≠ 0 := by
      intro hz
      have one : (1:K)=0 := by linear_combination 396*hz-35*hp
      exact one_ne_zero one
    have eq : (716:K)*((x-2965)*(x+2965))=0 := by
      linear_combination pow_eq_zero h - 777005*hp
    rcases mul_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left hu) with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)

def at0 : Certificate where
  f := [6635, 1209, 1483, 7172]
  g := [321, 1644, 25, 6650, 1238, 6765, 3626, 1866, 137, 4764, 7632, 5558]
  h := [6262, 972, 1265, 2364, 7417, 4203, 7725, 1112, 3195, 3468]
  a := [2793, 7141, 5578, 2424, 4925, 2870, 6149, 1825, 1606, 1404, 780, 6660, 7799, 7152, 3512, 3320, 427]
  b := [5409, 5289, 6009, 4602, 6176, 6080, 2438, 6778, 3122]
  c := [7986, 4044]
  d := [8675, 11657, 9206, 15418, 26596, 28080, 31109, 27437, 24243, 27638, 27645, 29334, 29497, 27327, 26819, 23690, 18327, 13675, 10609, 2520]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
theorem at0_identity {R : Type*} [CommRing R] (x : R) : identity at0 x := by
  simp only [identity,at0,horner,Int.cast_ofNat]
  ring

theorem at0_excludes {K : Type*} [Field K] (x : K) (hp : (8101:K)=0) :
    ¬ (horner x at0.f=0 ∧ horner x at0.g=0 ∧ horner x at0.h=0) :=
  excludes at0 x (at0_identity x) hp
#print axioms at0_excludes

def at2965 : Certificate where
  f := [1731, 1689, 3803, 4176, 1999, 4722, 2377, 32, 4669, 3746, 1231, 3300, 7708, 4051, 3972, 5379, 657, 750, 7566, 6039]
  g := [2833, 488, 8022, 7538, 3937, 2523, 7788, 7371, 88, 1210, 1129, 4167, 405, 1811, 661]
  h := [7920, 4464, 2313, 7663, 5043, 7206, 2442, 2505, 8052, 938, 5212, 8008, 5844, 2584, 964]
  a := []
  b := [1531, 45, 5025, 386, 3097, 4406, 8041, 2801, 4942, 3610, 1295, 6439, 3337, 4273]
  c := [600, 7277, 6012, 4163, 3886, 5584, 1043, 1793, 450, 939, 2151, 391, 3125, 5482]
  d := [1122, 7553, 13335, 11935, 21935, 26824, 29972, 29814, 38262, 40108, 36778, 40270, 46629, 57211, 42544, 45645, 36753, 32641, 27964, 19346, 16632, 12845, 10627, 10914, 11964, 6483, 3348, 1001]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
theorem at2965_identity {R : Type*} [CommRing R] (x : R) : identity at2965 x := by
  simp only [identity,at2965,horner,Int.cast_ofNat]
  ring

theorem at2965_excludes {K : Type*} [Field K] (x : K) (hp : (8101:K)=0) :
    ¬ (horner x at2965.f=0 ∧ horner x at2965.g=0 ∧ horner x at2965.h=0) :=
  excludes at2965 x (at2965_identity x) hp
#print axioms at2965_excludes

def at5136 : Certificate where
  f := [4677, 2113, 2179, 5354, 2643, 6710, 5847, 1569, 1205, 6986, 5696, 3225, 4477, 4256, 7209, 4062, 4593, 2176, 2528, 6039]
  g := [3125, 1928, 5662, 5866, 2498, 1696, 7820, 88, 4824, 7958, 1457, 5515, 7135, 7243, 7440]
  h := [5180, 3002, 1023, 7072, 2044, 3686, 2396, 2917, 7416, 139, 2557, 2586, 6264, 5052, 4232]
  a := []
  b := [7168, 24, 7983, 4958, 975, 7228, 6581, 4904, 7147, 6653, 7514, 6211, 6770, 3040]
  c := [3650, 6625, 6243, 3370, 3436, 3967, 7190, 6200, 6876, 2712, 3014, 7720, 5006, 1118]
  d := [5099, 7304, 15003, 17511, 20302, 26792, 33029, 29611, 48110, 50100, 45675, 65659, 64069, 67495, 82543, 69107, 66292, 56320, 57580, 60645, 52644, 45579, 39240, 34671, 31103, 22454, 12248, 3376]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
theorem at5136_identity {R : Type*} [CommRing R] (x : R) : identity at5136 x := by
  simp only [identity,at5136,horner,Int.cast_ofNat]
  ring

theorem at5136_excludes {K : Type*} [Field K] (x : K) (hp : (8101:K)=0) :
    ¬ (horner x at5136.f=0 ∧ horner x at5136.g=0 ∧ horner x at5136.h=0) :=
  excludes at5136 x (at5136_identity x) hp
#print axioms at5136_excludes

#print axioms tangent_roots
end MF25.BalancedSigmaAngular
