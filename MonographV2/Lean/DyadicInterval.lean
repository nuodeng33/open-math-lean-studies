import RationalInterval
namespace ChapterSixVolume
structure DyadicIvl where
  lo : ℤ
  hi : ℤ

def DyadicIvl.Holds (i : DyadicIvl) (S : ℤ) (x : ℝ) : Prop := (i.lo:ℝ) ≤ (S:ℝ)*x ∧ (S:ℝ)*x ≤ (i.hi:ℝ)
def ceilDivInt (a S : ℤ) : ℤ := -((-a)/S)
def DyadicIvl.add (i j : DyadicIvl) : DyadicIvl := ⟨i.lo+j.lo,i.hi+j.hi⟩
def DyadicIvl.neg (i : DyadicIvl) : DyadicIvl := ⟨-i.hi,-i.lo⟩
def DyadicIvl.mul (S : ℤ) (i j : DyadicIvl) : DyadicIvl := ⟨min (min (i.lo*j.lo) (i.lo*j.hi)) (min (i.hi*j.lo) (i.hi*j.hi))/S,ceilDivInt (max (max (i.lo*j.lo) (i.lo*j.hi)) (max (i.hi*j.lo) (i.hi*j.hi))) S⟩
def DyadicIvl.ofFrac (S a b : ℤ) : DyadicIvl := ⟨(S*a)/b,ceilDivInt (S*a) b⟩
def DyadicIvl.absUpper (i : DyadicIvl) : ℤ := max |i.lo| |i.hi|

theorem ediv_floor_bound (a S : ℤ) (hS : 0<S) : ((a/S:ℤ):ℝ)*(S:ℝ) ≤ (a:ℝ) := by
  exact_mod_cast Int.ediv_mul_le a hS.ne'
theorem ediv_ceil_bound (a S : ℤ) (hS : 0<S) : (a:ℝ) ≤ ((ceilDivInt a S:ℤ):ℝ)*(S:ℝ) := by
  have h:=ediv_floor_bound (-a) S hS
  unfold ceilDivInt
  push_cast at *
  linarith

theorem DyadicIvl.add_holds {S : ℤ} {i j : DyadicIvl} {x y : ℝ} (hx:i.Holds S x) (hy:j.Holds S y) : (i.add j).Holds S (x+y) := by
  unfold DyadicIvl.Holds DyadicIvl.add at *; push_cast; constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]

theorem DyadicIvl.mul_holds {S : ℤ} (hS:0<S) {i j:DyadicIvl} {x y:ℝ} (hx:i.Holds S x) (hy:j.Holds S y) : (DyadicIvl.mul S i j).Holds S (x*y) := by
  let p := min (min (i.lo*j.lo) (i.lo*j.hi)) (min (i.hi*j.lo) (i.hi*j.hi))
  let q := max (max (i.lo*j.lo) (i.lo*j.hi)) (max (i.hi*j.lo) (i.hi*j.hi))
  have hs : 0<(S:ℝ) := by exact_mod_cast hS
  have hc : (p:ℝ) ≤ ((S:ℝ)*x)*((S:ℝ)*y) ∧ ((S:ℝ)*x)*((S:ℝ)*y) ≤ (q:ℝ) := by
    dsimp [p,q]; push_cast
    exact corner_product_bounds hx hy
  change ((p/S:ℤ):ℝ) ≤ (S:ℝ)*(x*y) ∧ (S:ℝ)*(x*y) ≤ ((ceilDivInt q S:ℤ):ℝ)
  constructor
  · apply le_of_mul_le_mul_right ?_ hs
    calc _ ≤ (p:ℝ) := ediv_floor_bound p S hS
         _ ≤ ((S:ℝ)*x)*((S:ℝ)*y) := hc.1
         _ = _ := by ring
  · apply le_of_mul_le_mul_right ?_ hs
    calc _ = ((S:ℝ)*x)*((S:ℝ)*y) := by ring
         _ ≤ (q:ℝ) := hc.2
         _ ≤ _ := ediv_ceil_bound q S hS

theorem DyadicIvl.ofFrac_holds {S a b:ℤ} (hb:0<b) : (DyadicIvl.ofFrac S a b).Holds S ((a:ℝ)/(b:ℝ)) := by
  have hbr : 0<(b:ℝ) := by exact_mod_cast hb
  unfold DyadicIvl.ofFrac DyadicIvl.Holds
  rw [←mul_div_assoc]
  constructor
  · apply (le_div_iff₀ hbr).mpr
    exact_mod_cast Int.ediv_mul_le (S*a) hb.ne'
  · apply (div_le_iff₀ hbr).mpr
    simpa only [Int.cast_mul] using ediv_ceil_bound (S*a) b hb
#print axioms DyadicIvl.mul_holds
#print axioms DyadicIvl.ofFrac_holds
end ChapterSixVolume
