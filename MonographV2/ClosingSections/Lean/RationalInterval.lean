import SevenWindowCorners
import SignedTailRounded
namespace ChapterSixVolume
structure RationalIvl where
  lo : ℚ
  hi : ℚ

def RationalIvl.Holds (i : RationalIvl) (x : ℝ) : Prop := (i.lo:ℝ) ≤ x ∧ x ≤ (i.hi:ℝ)
def RationalIvl.add (i j : RationalIvl) : RationalIvl := ⟨i.lo+j.lo,i.hi+j.hi⟩
def RationalIvl.neg (i : RationalIvl) : RationalIvl := ⟨-i.hi,-i.lo⟩
def RationalIvl.mul (i j : RationalIvl) : RationalIvl := ⟨min (min (i.lo*j.lo) (i.lo*j.hi)) (min (i.hi*j.lo) (i.hi*j.hi)), max (max (i.lo*j.lo) (i.lo*j.hi)) (max (i.hi*j.lo) (i.hi*j.hi))⟩
def RationalIvl.absUpper (i : RationalIvl) : ℚ := max |i.lo| |i.hi|
def RationalIvl.Widened (i j : RationalIvl) : Prop := j.lo ≤ i.lo ∧ i.hi ≤ j.hi

theorem RationalIvl.add_holds {i j : RationalIvl} {x y : ℝ} (hx : i.Holds x) (hy : j.Holds y) : (i.add j).Holds (x+y) := by
  unfold RationalIvl.Holds RationalIvl.add at *; push_cast; exact ⟨add_le_add hx.1 hy.1,add_le_add hx.2 hy.2⟩
theorem RationalIvl.neg_holds {i:RationalIvl} {x:ℝ} (hx:i.Holds x) : i.neg.Holds (-x) := by
  unfold RationalIvl.Holds RationalIvl.neg at *; push_cast; exact ⟨neg_le_neg hx.2,neg_le_neg hx.1⟩
theorem RationalIvl.mul_holds {i j : RationalIvl} {x y:ℝ} (hx:i.Holds x) (hy:j.Holds y) : (i.mul j).Holds (x*y) := by
  unfold RationalIvl.Holds RationalIvl.mul at *; push_cast
  exact corner_product_bounds hx hy

theorem RationalIvl.absUpper_bound {i:RationalIvl} {x:ℝ} (hx:i.Holds x) : |x| ≤ (i.absUpper:ℝ) := by
  unfold RationalIvl.absUpper; push_cast
  rw [abs_le]; exact ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans hx.1),hx.2.trans ((le_abs_self _).trans (le_max_right _ _))⟩

theorem RationalIvl.widen_holds {i j:RationalIvl} {x:ℝ} (hij:i.Widened j) (hx:i.Holds x) : j.Holds x := by
  unfold RationalIvl.Holds at *
  unfold RationalIvl.Widened at hij
  exact ⟨((by exact_mod_cast hij.1 : (j.lo:ℝ) ≤ i.lo)).trans hx.1,hx.2.trans (by exact_mod_cast hij.2)⟩
#print axioms RationalIvl.mul_holds
#print axioms RationalIvl.widen_holds
end ChapterSixVolume
