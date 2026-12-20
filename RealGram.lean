module
public import GridPhysical
public import GridChart
@[expose] public section

/-! Interpret the nonnegative-offset cell guard, including its attained
W threshold, as inequalities on the actual affine gates. -/
open MeasureTheory Real Set
noncomputable section
namespace MAIS.CoinLine.Mixed.Geometry.Grid
variable {i k : ℕ} {z : Hidden} {q : Row}

theorem rel_cast (b : Box) (r c : ℕ) :
    (rel b r c : ℝ) = max (gate b.toHidden (r,c)) 0 := by
  unfold rel
  have he : ((b.x+b.y*r+b.z*c:ℕ):ℝ) - ((64*(1+r+c):ℕ):ℝ) =
      gate b.toHidden (r,c) := by
    push_cast
    dsimp [gate,Box.toHidden,coord]
    ring
  rw [←he]
  rcases le_total (64*(1+r+c)) (b.x+b.y*r+b.z*c) with h|h
  · rw [Nat.cast_sub h,max_eq_left (sub_nonneg.mpr (Nat.cast_le.mpr h))]
  · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,max_eq_right (sub_nonpos.mpr (Nat.cast_le.mpr h))]

theorem rel_zero (b : Box) (r c : ℕ) :
    rel b r c = 0 ↔ gate b.toHidden (r,c) ≤ 0 := by
  have he : (rel b r c : ℝ) = 0 ↔ rel b r c = 0 := Nat.cast_eq_zero
  rw [← he,rel_cast,max_eq_right_iff]

theorem not_off (ha : awake i = true) (hz : unitPiece i z) : ¬off 4 z := by
  intro h
  have hh (j : Datum 4) : g (bound i 0).toHidden j ≤ 0 :=
    (Triangle.ceiling (unit_bounds hz).1 j).trans (h j)
  have h0 : rel (bound i 0) 0 1 = 0 := by
    rw [rel_zero]
    simpa [g,x,Mixed.p,Mixed.c] using hh (3,0)
  have h1 : rel (bound i 0) 4 1 = 0 := by
    rw [rel_zero]
    simpa [g,x,Mixed.p,Mixed.c] using hh (3,3)
  have h2 : rel (bound i 0) 4 3 = 0 := by
    rw [rel_zero]
    simpa [g,x,Mixed.p,Mixed.c] using hh (1,3)
  have h3 : rel (bound i 0) 3 4 = 0 := by
    rw [rel_zero]
    simpa [g,x,Mixed.p,Mixed.c] using hh (0,3)
  have h4 : rel (bound i 0) 0 4 = 0 := by
    rw [rel_zero]
    simpa [g,x,Mixed.p,Mixed.c] using hh (0,0)
  simp [awake,h0,h1,h2,h3,h4] at ha

def target (i k : ℕ) : ℝ := level k ^ 2 * lower i

theorem gram_pair {a b c : ℕ} (h : 16384*a*b ≤ (128-k)^2 * lower i*c) :
    (a:ℝ)*b ≤ target i k*c := by
  have he : (16384:ℝ)*a*b ≤ ((128-k:ℕ):ℝ)^2 * lower i*c := by exact_mod_cast h
  unfold target level
  linarith only [he]

theorem guardW (hw : goodW i k = true) :
    (∀ m, gate (bound i 2).toHidden (Triangle.v (positive i) m) ≤ 0) ∧
    (∀ m n, max (gate (bound i 2).toHidden (Triangle.v (!positive i) m)) 0 *
      max (gate (bound i 2).toHidden (Triangle.v (!positive i) n)) 0 ≤
      target i k * ip (Triangle.v (!positive i) m) (Triangle.v (!positive i) n)) := by
  generalize h : positive i = s
  unfold goodW at hw
  rw [h] at hw
  cases s <;> simp only [Bool.false_eq_true,if_false,if_true,gram,Bool.and_eq_true,
    beq_iff_eq,decide_eq_true_eq,Nat.add_eq_zero] at hw
  all_goals
    rcases hw with ⟨⟨⟨h0,h1⟩,h2⟩,⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩⟩
    replace h0 := (rel_zero _ _ _).mp h0
    replace h1 := (rel_zero _ _ _).mp h1
    replace h2 := (rel_zero _ _ _).mp h2
    constructor
    · intro m
      fin_cases m <;> norm_num [Triangle.v] at h0 h1 h2 ⊢ <;> assumption
    · replace a := gram_pair a
      replace b := gram_pair b
      replace c := gram_pair c
      replace d := gram_pair d
      replace e := gram_pair e
      replace f := gram_pair f
      norm_num only [rel_cast,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at a b c d e f
      intro m n
      fin_cases m <;> fin_cases n <;> norm_num [Triangle.v,ip] <;>
        first | assumption | rw [mul_comm]; assumption

#print axioms guardW
end MAIS.CoinLine.Mixed.Geometry.Grid
