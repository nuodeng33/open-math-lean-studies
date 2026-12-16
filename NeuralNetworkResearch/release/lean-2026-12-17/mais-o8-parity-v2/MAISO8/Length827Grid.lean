import Std

/-!
Finite grid arithmetic of LENGTH-827 §2. Polynomial summation replaces
the inner loop only. All sixfold multiples below avoid division in the
telescope. The height square carries no label sign.
-/
namespace Length827Grid

def height (c p : Nat) : Int := 12*(p:Int) - (3060 + 5*(c:Int))
def lo (c : Nat) := (3060 + 5*c + 11)/12

def positive (c : Nat) := List.range' (lo c) (c - lo c)
def negative (c : Nat) :=
  List.range' (max (lo c) (c+1)) (828 - max (lo c) (c+1))

theorem interval (l n p : Nat) :
    p ∈ List.range' l n ↔ l ≤ p ∧ p < l+n := by
  rw [List.mem_range']
  simp only [Nat.one_mul]
  constructor
  · rintro ⟨i, hi, rfl⟩; omega
  · intro h; exact ⟨p-l, by omega, by omega⟩

theorem positive_iff (c p : Nat) (hc : c ≤ 827) :
    p ∈ positive c ↔ p ≤ 827 ∧ 0 ≤ height c p ∧ p < c := by
  rw [positive, interval]
  unfold height lo
  omega

theorem negative_iff (c p : Nat) :
    p ∈ negative c ↔ p ≤ 827 ∧ 0 ≤ height c p ∧ c < p := by
  rw [negative, interval]
  unfold height lo
  omega

/-- All ties, with exact sign split and none at top. -/
theorem tie_iff (c p : Nat) :
    (1 ≤ c ∧ c ≤ 827 ∧ p ≤ 827 ∧ c ≠ p ∧ height c p = 0) ↔
    ∃ i : Nat, 1 ≤ i ∧ i ≤ 68 ∧ c = 12*i ∧ p = 255+5*i := by
  unfold height
  constructor
  · intro h; exact ⟨c/12, by omega⟩
  · rintro ⟨i, hi, hi', rfl, rfl⟩; omega

theorem tie_sign (i : Nat) : 12*i < 255+5*i ↔ i ≤ 36 := by omega

structure Poly where
  a : Int
  b : Int
  d : Int

def eval (f : Poly) (p : Nat) :=
  f.a + f.b*(p:Int) + f.d*(p:Int)^2

def primitive6 (f : Poly) (n : Nat) : Int :=
  let x : Int := n
  6*f.a*x + 3*f.b*x*(x-1) + f.d*x*(x-1)*(2*x-1)

theorem telescope (f : Poly) (l n : Nat) :
    6 * ((List.range' l n).map (eval f)).sum =
      primitive6 f (l+n) - primitive6 f l := by
  induction n generalizing l with
  | zero => simp
  | succ n ih =>
    have one : primitive6 f (l+1) - primitive6 f l = 6*eval f l := by
      simp only [primitive6, eval, Int.natCast_add, Int.natCast_one]
      grind
    simp only [List.range', List.map_cons, List.sum_cons, Int.mul_add, ih]
    rw [show l + n.succ = l+1+n by omega]
    omega

inductive Field where
  | count | price | coin | balance | square

def poly (f : Field) (c : Nat) (y : Int) : Poly :=
  let h := 3060 + 5*(c:Int)
  match f with
  | .count => ⟨y,0,0⟩
  | .price => ⟨0,y,0⟩
  | .coin => ⟨y*c,0,0⟩
  | .balance => ⟨-y*h,12*y,0⟩
  | .square => ⟨h^2,-24*h,144⟩

def term (f : Field) (c : Nat) (y : Int) (p : Nat) : Int :=
  match f with
  | .count => y
  | .price => y*p
  | .coin => y*c
  | .balance => y*height c p
  | .square => (height c p)^2

theorem term_eq (f : Field) (c : Nat) (y : Int) :
    term f c y = eval (poly f c y) := by
  funext p
  cases f <;> simp [term, poly, eval, height]
  all_goals
    generalize (3060 + 5*(c:Int)) = u
    generalize (p:Int) = v
    clear c p
    grind

def row (f : Field) (c : Nat) : Int :=
  ((positive c).map (term f c 1)).sum + ((negative c).map (term f c (-1))).sum

def row6 (f : Field) (c : Nat) : Int :=
  let l := lo c
  let r := max l (c+1)
  let a := poly f c 1
  let b := poly f c (-1)
  (primitive6 a (l+(c-l)) - primitive6 a l) +
  (primitive6 b (r+(828-r)) - primitive6 b r)

theorem row_correct (f : Field) (c : Nat) : 6*row f c = row6 f c := by
  unfold row positive negative
  rw [Int.mul_add, term_eq, term_eq, telescope, telescope]
  rfl

def grid (f : Field) := ((List.range' 1 827).map (row f)).sum
def grid6 (f : Field) := ((List.range' 1 827).map (row6 f)).sum

theorem grid_correct (f : Field) : 6 * grid f = grid6 f := by
  unfold grid grid6
  generalize List.range' 1 827 = cs
  induction cs with
  | nil => simp
  | cons c cs ih => rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,
      Int.mul_add,row_correct,ih]

set_option maxHeartbeats 1200000 in

theorem totals (f : Field) :
    grid f = match f with
    | .count => -241914
    | .price => -148241532
    | .coin => -55317283
    | .balance => -762055129
    | .square => 3010908870805 := by
  have aux (g : Field) (n : Int) (h : grid6 g = n*6) : grid g = n := by
    have := grid_correct g
    omega
  cases f <;> apply aux <;> decide +kernel

def top (f : Field) : Int :=
  match f with
  | .count => 227
  | .price => 227*713
  | .coin => 227*827
  | .balance => 308947
  | .square => 560839139

theorem top_totals (f : Field) : row f 827 = top f := by
  have h : row6 f 827 = top f * 6 := by cases f <;> decide +kernel
  have := row_correct f 827
  omega


/-- Common denominator for G_F is D, with W-1 = -A/D. -/
def D : Int := 227*1361
def A : Int := grid .balance
def weighted (f : Field) := D * grid f - A * row f 827

theorem weighted_totals :
    D = 308947 ∧ D-A = 762364076 ∧ D-A > 2*827*D ∧
    weighted .count = 98247909725 ∧
    weighted .price = 77540608096975 ∧
    weighted .coin = 125969738681040 ∧
    weighted .balance = 0 ∧
    12*weighted .price - 3060*weighted .count - 5*weighted .coin = 0 := by
  simp only [weighted, A, totals, top_totals]
  decide +kernel

/-- Cross-multiplied epsilon, K and the norm comparison from §5.
Here K = ε * weighted(.square) / (D * 4 * 12² * 827⁴). -/
def en : Int := 255499169
def ed : Int := 1017554298
def kn : Int := 226266934221247711
def kd : Int := 55251663062913440064

theorem parameters :
    en*(827*D-A) = ed*(827*D) ∧
    kn*(ed*D*4*12^2*827^4) = kd*en*weighted .square ∧
    0 < en ∧ 0 < ed ∧ 0 < kn ∧ 0 < kd ∧
    2*(255^2*12^2+12^2+5^2)*kd < 47*kn*12^2*827^2 ∧
    47*en < 12*ed := by
  simp only [weighted, A, totals, top_totals]
  decide +kernel

def residue (i : Nat) : Int :=
  (if i ≤ 36 then -1 else 1)*(12*(i:Int)-827)

def pref (j : Nat) := ((List.range' 1 j).map residue).sum

/-- Prefix sizes 0..68 and complements of sizes 1..67. -/
def sectors :=
  (List.range 69).map (fun j => pref j % 1361) ++
  (List.range' 1 67).map (fun j => (pref 68 - pref j) % 1361)

set_option maxHeartbeats 1200000 in
theorem separated : sectors.length = 136 ∧ sectors.Nodup := by
  decide +kernel

theorem contact :
    ((255^2*12^2+12^2+5^2 : Nat) % 1361 ≠ 0) ∧
    ((1+713^2+827^2 : Nat) % 1361 ≠ 0) ∧
    ∀ i : Nat, 1 ≤ i → i ≤ 68 →
      (1+713*(255+5*i)+827*(12*i)) % 1361 ≠ 0 ∧
      (827-12*i) % 1361 ≠ 0 := by
  refine ⟨by decide, by decide, ?_⟩
  have h : (List.range' 1 68).all (fun i =>
      decide ((1+713*(255+5*i)+827*(12*i)) % 1361 ≠ 0 ∧
      (827-12*i) % 1361 ≠ 0)) = true := by decide +kernel
  intro i hl hu
  exact of_decide_eq_true (List.all_eq_true.mp h i ((interval ..).mpr (by omega)))

theorem prime1361 (a b : Nat) (e : a*b = 1361) : a = 1 ∨ b = 1 := by
  have small : ∀ k : Nat, k ≤ 36 → k ∣ 1361 → k = 1 := by
    have h : (List.range 37).all (fun k => decide (k ∣ 1361 → k = 1)) = true := by
      decide +kernel
    intro k hk
    exact of_decide_eq_true (List.all_eq_true.mp h k (List.mem_range.mpr (by omega)))
  by_cases ha : a ≤ 36
  · exact .inl (small a ha ⟨b,e.symm⟩)
  by_cases hb : b ≤ 36
  · exact .inr (small b hb ⟨a,by rw [Nat.mul_comm,e]⟩)
  have := Nat.mul_le_mul (show 37 ≤ a by omega) (show 37 ≤ b by omega)
  omega

theorem coprime : Nat.gcd A.natAbs D.natAbs = 1 := by
  have h : A = -762055129 := totals .balance
  rw [h]
  decide +kernel

/- §4. One common denominator D*827³ for G and E.
   Tie totals are unsigned. The first 36 indices have negative label. -/
def tieSum (f : Field) (start len : Nat) :=
  ((List.range' start len).map (fun i => term f (12*i) 1 (255+5*i))).sum

def numerator (f : Field) : Int :=
  match f with
  | .price => 77540608096975
  | .coin => 125969738681040
  | _ => 0

theorem numerators : numerator .price = weighted .price ∧
    numerator .coin = weighted .coin :=
  ⟨weighted_totals.2.2.2.2.1.symm, weighted_totals.2.2.2.2.2.1.symm⟩

def low (f : Field) := numerator f - D*tieSum f 37 32
def high (f : Field) := numerator f + D*tieSum f 1 36
def ep (f : Field) := 12*827*D*tieSum f 37 32
def em (f : Field) := 12*827*D*tieSum f 1 36

/-- For t=n/d, the expression defining J₀ before taking the maximum
is capNum / (capDen * D * 827³). -/
def capDen (n d : Int) := n*(2*d*9924-n)
def capNum (n d : Int) :=
  (high .coin*n + ep .coin*d)*d*9924 - low .coin*capDen n d

def gap (u v c : Int) :=
  (3060*255+255*5*c+12)*u - (3060*c-5)*v

def testGap (n d c : Int) := gap (low .price * capDen n d) (capNum n d) c

theorem guard_constants :
    0 < low .price ∧ 0 < low .coin ∧
    em .price < ep .price ∧ em .coin < ep .coin ∧
    10*em .coin < 3*low .coin ∧
    0 < capDen 3 10 ∧ 0 < capDen 9924 1 ∧
    0 < testGap 3 10 1 ∧ 0 < testGap 3 10 827 ∧
    0 < testGap 9924 1 1 ∧ 0 < testGap 9924 1 827 := by

  decide +kernel

private theorem interpolate (u v c : Int) (hc : 1 ≤ c) (hc' : c ≤ 827)
    (a : 0 < gap u v 1) (b : 0 < gap u v 827) : 0 < gap u v c := by
  have e : 826*gap u v c = (827-c)*gap u v 1 + (c-1)*gap u v 827 := by
    unfold gap
    grind
  have h1 := Int.mul_nonneg (show 0 ≤ 827-c by omega) (Int.le_of_lt a)
  have h2 := Int.mul_nonneg (show 0 ≤ c-1 by omega) (Int.le_of_lt b)
  by_cases h : c = 1
  · exact h.symm ▸ a
  have := Int.mul_pos (show 0 < c-1 by omega) b
  omega

theorem guard (c : Int) (lc : 1 ≤ c) (uc : c ≤ 827) :
    0 < testGap 3 10 c ∧ 0 < testGap 9924 1 c := by
  obtain ⟨_,_,_,_,_,_,_,a,b,e,f⟩ := guard_constants
  exact ⟨interpolate _ _ c lc uc a b, interpolate _ _ c lc uc e f⟩

#print axioms numerators
#print axioms prime1361
#print axioms coprime
#print axioms guard_constants
#print axioms guard
#print axioms tie_sign
#print axioms positive_iff
#print axioms negative_iff
#print axioms tie_iff
#print axioms totals
#print axioms top_totals
#print axioms weighted_totals
#print axioms parameters
#print axioms separated
#print axioms contact

end Length827Grid
