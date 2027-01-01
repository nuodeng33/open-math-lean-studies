import BlockTraceLast

noncomputable section
namespace BlockTrace

open Polynomial

variable {R K : Type*} [CommRing R] [Field K] [CharZero K] {b : ℕ} {w N S : R}

def input (w S : R) (i : ℕ) := phase (w*S)^i

def probe (f : K →+* R) (q : ℕ → K) (b : ℕ) (w S : R) :=
    endRow f q b (power 2 b w S) (w^(2*b)) (input w S)

theorem aligned (w S : R) (i : ℕ) :
    input w S (i+1) = phase (w*S)*input w S i := pow_succ' _ _

theorem aligned_wire (i : ℕ) (hi : i+1<b) :
    wire (power 2 b w S) (w^(2*b)) (input w S) i=0 :=
  zero_wires w S _ (fun j _ => aligned w S j) i hi

omit [CharZero K] in
theorem evaluate (f : K →+* R) (q : ℕ → K) (hb : 2≤b) (w S : R) :
    probe f q b w S = readout f q b w S :=
  end_read f q hb _ _ _ (fun j _ => aligned w S j) (pow_zero _)

theorem unit_signal (x v : R) (hx : x ≠ 0) (hv : IsUnit v) : x*v ≠ 0 := by
  obtain ⟨d,hd⟩ := hv.exists_right_inv
  intro h
  apply hx
  calc
    _ = x*(v*d) := by rw [hd,mul_one]
    _ = 0 := by rw [← mul_assoc,h,zero_mul]

theorem uniform_matrix (hb : 2≤b) (h₂ : IsUnit (2:R)) (hu : IsUnit (b:R)) (f : K →+* R) :
    ∃ q : ℕ → K, ∀ w : R, w^(4*b)=0 →
      probe f q b w 1=0 ∧ ∀ N, IsNilpotent N → w^(4*b-2)*N ≠ 0 →
        probe f q b w (1+w^(b-2)*N) ≠ 0 := by
  obtain ⟨q,hq⟩ := at_width hb h₂ hu f
  refine ⟨q,fun w hw => ⟨(evaluate f q hb _ _).trans (hq w hw).1,?_⟩⟩
  intro N hn ne
  obtain ⟨v,hv,h⟩ := (hq w hw).2 N hn
  rw [evaluate f q hb,h]
  exact unit_signal _ _ ne hv

omit [CharZero K] in
theorem subcritical (hb : 2≤b) (h₂ : IsUnit (2:R)) (f : K →+* R)
    (hw : w^(4*b)=0) (hn : IsNilpotent N)
    {k : ℕ} (hk : k<b) (F : Matrix (Fin k) (Fin k) K[X][X])
    (h : ∀ i j, (F i j).natDegree ≤ 1) :
    agrees w (F.map (two f (power 2 b w (1+w^(b-2)*N)) (w^(2*b)))).det
      (F.map (two f (power 2 b w 1) (w^(2*b)))).det := by
  exact arbitrary_minor (a:=2) (d:=b-1) (m:=2) (nil_small ⟨_,hw⟩)
    (add_unit_nil _ hn w b) (by decide) (by simpa using h₂) f F h
    (by simpa using (show b-1<b by omega)) (by omega)

theorem band {n k j : ℕ} (hk : k<2*b) (h : j+n-k ≤ n/2) (h' : j ≤ n/2) : j<b := by
  omega

theorem half_band {n k j : ℕ} (hk : k<2*b) (h : j+(n-k) ≤ n/2) : j<b := by
  apply band (n:=n) hk <;> omega

theorem band_separation {h n j : ℕ} (hh : h < n) (hj : j < b) (k : ℕ) :
    b*h + j < b*n + k := by
  have g := Nat.mul_le_mul_left b (show h+1 ≤ n by omega)
  rw [Nat.mul_succ] at g
  omega

theorem schur {A : Type*} [Ring A] (l y z q : A) :
    -z*(1+l) + (y-z*q)*y = y*y-z-z*l-z*q*y := by
  rw [sub_mul,mul_add,neg_mul,neg_mul,mul_one]
  abel

end BlockTrace
