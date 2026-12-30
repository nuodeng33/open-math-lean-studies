import IsoChernMukai

/-! The codimension grading of the three dual-number variables. The
two projections forget the unused source coordinate. -/
noncomputable section
namespace IsoChern.Triple
open IsoMukai TrivSqZeroExt

def pack (a b c d e f g h : ℚ) : Triple := (((a,b),(c,d)),((e,f),(g,h)))

def grade (n : ℕ) (v : Triple) : Triple :=
  match n with
  | 0 => pack (rk v) 0 0 0 0 0 0 0
  | 1 => pack 0 (z v) (y v) 0 (x v) 0 0 0
  | 2 => pack 0 0 0 (yz v) 0 (xz v) (xy v) 0
  | 3 => pack 0 0 0 0 0 0 0 (xyz v)
  | _ + 4 => 0

def dual (v : Triple) : Triple :=
  pack (rk v) (-z v) (-y v) (yz v) (-x v) (xz v) (xy v) (-xyz v)

theorem jet13_mul (u v : Triple) : jet13 (u * v) = (jet13 u).mul (jet13 v) := by
  simp only [jet13, Jet.mul, rk, x, z, xz, fst_mul, DualNumber.snd_mul, fst_add, snd_add,
    Jet.mk.injEq]
  exact ⟨trivial, by ring, by ring, by ring⟩

theorem jet23_mul (u v : Triple) : jet23 (u * v) = (jet23 u).mul (jet23 v) := by
  simp only [jet23, Jet.mul, rk, y, z, yz, fst_mul, DualNumber.snd_mul, fst_add, snd_add,
    Jet.mk.injEq]
  exact ⟨trivial, by ring, by ring, by ring⟩

theorem jet13_dual (u : Triple) : jet13 (dual u) = (jet13 u).dual := rfl
theorem jet23_dual (u : Triple) : jet23 (dual u) = (jet23 u).dual := rfl

theorem jet13_clear (u : Triple) : jet13 (clearX u) = (jet13 u).restrict := rfl
theorem jet23_clear (u : Triple) : jet23 (clearY u) = (jet23 u).restrict := rfl

theorem pack_add (a b c d e f g h a' b' c' d' e' f' g' h' : ℚ) :
    pack a b c d e f g h + pack a' b' c' d' e' f' g' h' =
      pack (a+a') (b+b') (c+c') (d+d') (e+e') (f+f') (g+g') (h+h') := rfl

theorem split_first (v : Triple) :
    grade 1 v = clearZ (clearY (grade 1 v)) + clearZ (clearX (grade 1 v)) +
      clearY (clearX (grade 1 v)) := by
  change pack 0 (z v) (y v) 0 (x v) 0 0 0 =
    pack 0 0 0 0 (x v) 0 0 0 + pack 0 0 (y v) 0 0 0 0 0 +
      pack 0 (z v) 0 0 0 0 0 0
  simp only [pack_add, add_zero, zero_add]

theorem clearX_twice (v : Triple) : clearX (clearX v) = clearX v := rfl
theorem clearY_twice (v : Triple) : clearY (clearY v) = clearY v := rfl
theorem clearZ_twice (v : Triple) : clearZ (clearZ v) = clearZ v := rfl

theorem clearXY (v : Triple) : clearX (clearY v) = clearY (clearX v) := rfl
theorem clearXZ (v : Triple) : clearX (clearZ v) = clearZ (clearX v) := rfl
theorem clearYZ (v : Triple) : clearY (clearZ v) = clearZ (clearY v) := rfl

end IsoChern.Triple
