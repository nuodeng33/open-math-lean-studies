import Init

namespace BoundedAlignment

abbrev Word := Nat × Nat × Nat × Nat × Nat

def canonical (w : Word) : Bool :=
  let (n,a,b,c,d) := w
  2 ≤ n && 0 < a && a ≤ b && b ≤ c && c ≤ d && d < n &&
    (a+b+c+d)%n == 0 && Nat.gcd n (Nat.gcd a (Nat.gcd b (Nat.gcd c d))) == 1

def reading (w : Word) (j : Nat) : Nat :=
  let (n,a,b,c,d) := w
  (j*a%n + j*b%n + j*c%n + j*d%n)/n

def active (w : Word) (j : Nat) : Bool := reading w j == 2

def tag (w : Word) : Nat :=
  (active w 19).toNat + 2*(active w 23).toNat +
    4*(active w 89).toNat + 8*(active w 419).toNat

def signs (rev : Bool) (x y : Nat) : Prop :=
  if rev then x+y=4 else x=y

def compareAt (x y : Word) (rev : Bool) (j : Nat) : Bool :=
  if rev then (reading x j + reading y j == 4) else (reading x j == reading y j)

def lineOK (m : Nat) (x y : Word) (rev : Bool) : Bool :=
  0 < m && m%x.1 == 0 && m%y.1 == 0 &&
    (List.range m).all fun j => Nat.gcd j m != 1 || compareAt x y rev j

theorem factor_mod (n m j a : Nat) (h : n ∣ m) : j%m*a%n = j*a%n := by
  calc
    _ = (j%m%n)*a%n := (Nat.mod_mul_mod (j%m) a n).symm
    _ = j*a%n := by rw [Nat.mod_mod_of_dvd j h, Nat.mod_mul_mod]

theorem reading_mod {w : Word} {m : Nat} (j : Nat) (h : w.1 ∣ m) :
    reading w (j%m) = reading w j := by
  rcases w with ⟨n,a,b,c,d⟩
  change n ∣ m at h
  simp only [reading, factor_mod n m j _ h]

theorem line_all {m : Nat} {x y : Word} {rev : Bool} (hyp : lineOK m x y rev)
    (j : Nat) (hj : j.Coprime m) : signs rev (reading x j) (reading y j) := by
  simp only [lineOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hyp
  obtain ⟨⟨⟨hm,hx⟩,hy⟩,h⟩ := hyp
  have gcd : (j%m).gcd m = 1 := by
    rw [← Nat.gcd_rec, Nat.gcd_comm]
    exact hj.gcd_eq_one
  have h' := List.all_eq_true.mp h (j%m) (List.mem_range.mpr (Nat.mod_lt j hm))
  cases rev <;> simpa [signs, compareAt, gcd, reading_mod j (Nat.dvd_of_mod_eq_zero hx),
    reading_mod j (Nat.dvd_of_mod_eq_zero hy)] using h'

def compatible (x y : Word) : Prop :=
  ∀ j : Nat, Nat.Coprime j x.1 → Nat.Coprime j y.1 → active x j = active y j

def probes (w : Word) : Bool :=
  (19 : Nat).gcd w.1 == 1 && (23 : Nat).gcd w.1 == 1 &&
    (89 : Nat).gcd w.1 == 1 && (419 : Nat).gcd w.1 == 1

theorem same_tag {x y : Word} (hx : probes x) (hy : probes y)
    (h : compatible x y) : tag x = tag y := by
  simp only [probes, Bool.and_eq_true, beq_iff_eq] at hx hy
  obtain ⟨⟨⟨ha,hb⟩,hc⟩,hd⟩ := hx
  obtain ⟨⟨⟨ha',hb'⟩,hc'⟩,hd'⟩ := hy
  unfold tag
  rw [h 19 ha ha', h 23 hb hb', h 89 hc hc', h 419 hd hd']

end BoundedAlignment
