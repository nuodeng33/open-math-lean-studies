import FirstPeakOcticMidOps

/-! A full antidiagonal of the second divisor, certified in consecutive
intervals. End products retain exactly the unscaled R and Z expressions. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Mid.Dense
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
open MultiplicationBudget.BReflection.TransferBase64
open MultiplicationBudget.BReflection.GeometricMass.Peak.Integer Fast
noncomputable section
set_option maxHeartbeats 16500000
set_option maxRecDepth 72000

abbrev dz : ℚ := 98304*86973087744
abbrev dr : ℚ := dz*12288

def Piece (w : List IP) (k n : ℕ) (p : IP) : Prop :=
  ∀ {K : Type} [CommRing K] (x : ℕ → K),
    scalar x p=scalar x ((w.drop k).take n).flatten

def Code (d : ℚ) (e : Expr) (p : IP) : Prop :=
  ∀ {K : Type} [CommRing K] [Algebra ℚ K] (x : ℕ → K), x 0^(0+1)=0 →
    scalar x p=algebraMap ℚ K d*e.read x

variable {p q t : IP} {w : List IP} {k n m : ℕ}

theorem leaf (h : collect 8 ((w.drop k).take n)=p) : Piece w k n p := by
  intro K _ x
  rw [←h,scalar_collect]

theorem Piece.join (a : Piece w k n p) (b : Piece w (k+n) m q) (e : plus p q=t) :
    Piece w k (n+m) t := by
  intro K _ x
  rw [←e,plus,scalar_aux,a x,b x,List.take_add,List.drop_drop,List.flatten_append,scalar_append]

variable {F : Type} [CommRing F]

theorem shift_const (x : ℕ → F) (a : ℤ) : ∀ t,
    scalar x (shift 0 a t)=(a:F)*scalar x t
  | [] => by simp [scalar,Integer.shift]
  | (i,c)::r => by rw [Integer.shift,scalar,zero_add,shift_const x a r,scalar,Int.cast_mul,mul_add,mul_assoc]

theorem negate (x : ℕ → F) : ∀ t : List IP,
    scalar x (t.map (shift 0 (-1))).flatten= -scalar x t.flatten
  | [] => by simp [scalar]
  | _::r => by
    rw [List.map_cons,List.flatten_cons,List.flatten_cons,scalar_append,scalar_append,
      shift_const,negate x r]
    rw [Int.cast_neg,Int.cast_one]
    ring

def sourceBlock (i : ℕ) := iY3.getD i [] ::
    (blocks (diagonal iD3 iQ3 i (i+1))).map (shift 0 (-1))

theorem Piece.finish {i : ℕ} (a : Piece (sourceBlock i) 0 n p) (h : (sourceBlock i).length ≤ n) :
    Code dz (Z i) p := by
  intro K _ _ x hx
  have eq := scalar_times x denominator_iD3 denominator_iQ3 safe_iD3 safe_iQ3 i
  unfold times at eq
  rw [a x,List.drop_zero,List.take_of_length_le h,sourceBlock,List.flatten_cons,scalar_append,
    negate,←scalar_collect x 8,eq,scalar_get x denominator_iY3]
  change _=algebraMap ℚ K dz * value x (diff 0 Y D Q i)
  rw [value_diff x hx Y okD okQ,coeff_sub,mul_sub,sub_eq_add_neg]

def headPiece (b : IP) (z : IP) (s : IP) : IP :=
  plus (shift 0 12288 z) (shift 0 (-1) (collect 8 (products b s)))

theorem projected {i : ℕ} {b : List IP} (hc : clears 12288 B b) (g : b.all safe=true)
    (a : Code dz (Z i) p) (a0 : Code dz (Z 8) q) (sq : safe q=true)
    (e : headPiece (b.getD i []) p q=t) : Code dr (R i) t := by
  intro K _ _ x hx
  rw [←e,headPiece,plus,scalar_aux,shift_const,shift_const,scalar_collect,
    scalar_products x _ _ (guard g _) sq,scalar_get x hc,a x hx,a0 x hx,
    R,Expr.read_sub,Expr.read_mul,slot_read,
    show algebraMap ℚ K dr=algebraMap ℚ K dz * algebraMap ℚ K 12288 from
      map_mul (algebraMap ℚ K) dz 12288]
  simp only [Int.cast_neg,Int.cast_one,Int.cast_ofNat,map_ofNat]
  ring

theorem shift_letter (x : ℕ → F) {j : ℕ} (hj : j<43)
    (valid : mkeyExpsLe 43 31 (64^j)=true) (ok : safe p=true) :
    scalar x (shift (64^j) 1 p)=x j*scalar x p := by
  have h := evalMKey_single x 1 (by decide) 43 0 j hj
  simp only [one_mul,pow_one,zero_add] at h
  rw [scalar_shift x valid _ _ ok,h,Int.cast_one,one_mul]

def joint (v : ℤ) (p q t : IP) : IP :=
  plus (shift 0 v p) (shift 0 (-1) (plus (shift (64^12) 1 q) (shift (64^11) 1 t)))

theorem lift_joint {i j k : ℕ} {u : IP}
    (a : Code dr (R i) p) (b : Code dr (R j) q) (c : Code dr (R k) t)
    (hq : safe q=true) (ht : safe t=true) (v : ℤ) (hv : v≠0)
    (e : joint v p q t=u) :
    Code (v*dr) (R i-num (1/v)*Mid.line (R j) (R k)) u := by
  intro K _ _ x hx
  have n : (v:K)*algebraMap ℚ K (1/v)=1 := by
    rw [←map_intCast (algebraMap ℚ K),←map_mul,
      mul_div_cancel₀ _ (Int.cast_ne_zero.mpr hv : (v:ℚ)≠0),map_one]
  rw [←e,joint,plus,scalar_aux,shift_const,shift_const,plus,scalar_aux,
    shift_letter x (by decide : 12<43) (by decide) hq,
    shift_letter x (by decide : 11<43) (by decide) ht,a x hx,b x hx,c x hx,
    Expr.read_sub,Expr.read_mul,num_read,Mid.line,Expr.read_add,Expr.read_mul,Expr.read_mul,
    letter_read x 12 (by decide) (by decide),letter_read x 11 (by decide) (by decide),
    map_mul (algebraMap ℚ K) (v:ℚ) dr,map_intCast,Int.cast_neg,Int.cast_one]
  linear_combination (algebraMap ℚ K dr*(x 12*(R j).read x+x 11*(R k).read x))*n

#print axioms Piece.join
#print axioms Piece.finish
#print axioms projected
#print axioms lift_joint
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Mid.Dense
