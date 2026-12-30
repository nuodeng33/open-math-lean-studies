namespace PairedSections
variable {R : Type} [Lean.Grind.CommRing R]

theorem weighted (a b c d e f g h i : R)
    (r2 : 2*(d+3*e+f+g+2*h+i) = 0)
    (r3 : 3*(b+c+i) = 0) (r5 : 5*(a+i) = 0) (r7 : 7*(a+e) = 0)
    (r11 : 11*g = 0) (r13 : 13*h = 0) (r17 : 17*d = 0)
    (r19 : 19*b = 0) (r29 : 29*c = 0) (r43 : 43*f = 0) :
    a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ e=0 ∧ f=0 ∧ g=0 ∧ h=0 ∧ i=0 := by
  grind

def steps (p n : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => if n%p=0 then 1 + steps p (n/p) k else 0

def ord (p n : Nat) := steps p n n

def rows := [2,3,5,7,11,13,17,19,29,43]
def deltas := [35,57,87,34,56,86,22,52,30]

theorem entry_ok :
    rows.all (fun p => deltas.all (fun n =>
      n % (p^ord p n) == 0 && n % (p^(ord p n + 1)) != 0)) = true := by
  decide +kernel

theorem rows_prime : rows.all (fun p =>
    (List.range 44).all (fun q => q < 2 || p ≤ q || p%q != 0) &&
    2 ≤ p && p ≤ 43) = true := by
  decide +kernel

def natMul (k : Nat) (x : R) := @Nat.cast R Lean.Grind.Semiring.natCast k * x

def measure (p : Nat) (a b c d e f g h i : R) :=
    natMul (ord p 35) a + natMul (ord p 57) b + natMul (ord p 87) c +
    natMul (ord p 34) d + natMul (ord p 56) e + natMul (ord p 86) f +
    natMul (ord p 22) g + natMul (ord p 52) h + natMul (ord p 30) i

theorem all_primes (a b c d e f g h i : R)
    (H : ∀ p ∈ rows, natMul p (measure p a b c d e f g h i) = 0) :
    a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ e=0 ∧ f=0 ∧ g=0 ∧ h=0 ∧ i=0 := by
  apply weighted
  · have h2 := H 2 (by decide)
    change natMul 2 (natMul 0 a+natMul 0 b+natMul 0 c+natMul 1 d+natMul 3 e+natMul 1 f+natMul 1 g+natMul 2 h+natMul 1 i) = 0 at h2
    simp only [natMul, ← Lean.Grind.Semiring.ofNat_eq_natCast] at h2
    grind
  · have h3 := H 3 (by decide)
    change natMul 3 (natMul 0 a+natMul 1 b+natMul 1 c+natMul 0 d+natMul 0 e+natMul 0 f+natMul 0 g+natMul 0 h+natMul 1 i) = 0 at h3
    simp only [natMul, ← Lean.Grind.Semiring.ofNat_eq_natCast] at h3
    grind
  · have h5 := H 5 (by decide)
    change natMul 5 (natMul 1 a+natMul 0 b+natMul 0 c+natMul 0 d+natMul 0 e+natMul 0 f+natMul 0 g+natMul 0 h+natMul 1 i) = 0 at h5
    simp only [natMul, ← Lean.Grind.Semiring.ofNat_eq_natCast] at h5
    grind
  · have h7 := H 7 (by decide)
    change natMul 7 (natMul 1 a+natMul 0 b+natMul 0 c+natMul 0 d+natMul 1 e+natMul 0 f+natMul 0 g+natMul 0 h+natMul 0 i) = 0 at h7
    simp only [natMul, ← Lean.Grind.Semiring.ofNat_eq_natCast] at h7
    grind
  · have h11 := H 11 (by decide)
    change natMul 11 (natMul 0 a+natMul 0 b+natMul 0 c+natMul 0 d+natMul 0 e+natMul 0 f+natMul 1 g+natMul 0 h+natMul 0 i) = 0 at h11
    simp only [natMul, ← Lean.Grind.Semiring.ofNat_eq_natCast] at h11
    grind
  · have h13 := H 13 (by decide)
    change natMul 13 (natMul 0 a+natMul 0 b+natMul 0 c+natMul 0 d+natMul 0 e+natMul 0 f+natMul 0 g+natMul 1 h+natMul 0 i) = 0 at h13
    simp only [natMul, ← Lean.Grind.Semiring.ofNat_eq_natCast] at h13
    grind
  · have h17 := H 17 (by decide)
    change natMul 17 (natMul 0 a+natMul 0 b+natMul 0 c+natMul 1 d+natMul 0 e+natMul 0 f+natMul 0 g+natMul 0 h+natMul 0 i) = 0 at h17
    simp only [natMul, ← Lean.Grind.Semiring.ofNat_eq_natCast] at h17
    grind
  · have h19 := H 19 (by decide)
    change natMul 19 (natMul 0 a+natMul 1 b+natMul 0 c+natMul 0 d+natMul 0 e+natMul 0 f+natMul 0 g+natMul 0 h+natMul 0 i) = 0 at h19
    simp only [natMul, ← Lean.Grind.Semiring.ofNat_eq_natCast] at h19
    grind
  · have h29 := H 29 (by decide)
    change natMul 29 (natMul 0 a+natMul 0 b+natMul 1 c+natMul 0 d+natMul 0 e+natMul 0 f+natMul 0 g+natMul 0 h+natMul 0 i) = 0 at h29
    simp only [natMul, ← Lean.Grind.Semiring.ofNat_eq_natCast] at h29
    grind
  · have h43 := H 43 (by decide)
    change natMul 43 (natMul 0 a+natMul 0 b+natMul 0 c+natMul 0 d+natMul 0 e+natMul 1 f+natMul 0 g+natMul 0 h+natMul 0 i) = 0 at h43
    simp only [natMul, ← Lean.Grind.Semiring.ofNat_eq_natCast] at h43
    grind

end PairedSections
