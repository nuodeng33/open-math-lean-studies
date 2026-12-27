module
public import Packet16.Groups

/-! Verify four simultaneous weighted sums. Each input position contains
a single coefficient in a 64-bit word. Multiplication by a scalar whose
four 16-bit fields lie in [0,31] copies the input into four channels. -/
@[expose] public section
namespace MultiplicationBudget.BReflection.TransferWide.Packet.Four
open Short
set_option maxHeartbeats 1200000
set_option maxRecDepth 30000

abbrev scalarMask : ℕ := 0x001f001f001f001f
def tap (a : ℕ) := a &&& scalarMask

theorem maskSmall : Small scalarMask 31 := mask_ok 4 _ (by decide)

theorem readCell (x i j : ℕ) (hj : j < 4) :
    cell x (4*i+j) = cell (digit x i) j := by
  have hd : R^j*R ∣ B := by
    rw [← pow_succ, show B = R^4 by decide]
    exact pow_dvd_pow R hj
  have aux (z : ℕ) : z/R^j%R=z%B/R^j%R := by
    rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ hd]
  unfold cell digit
  rw [pow_add, pow_mul R 4 i, show R^4 = B from rfl, ← Nat.div_div_eq_div_mul]
  exact aux _

theorem distribute {x : ℕ} (hx : Bound x 31) (a i j : ℕ) (hj : j < 4) :
    cell (tap a*x) (4*i+j) = cell (tap a) j * digit x i := by
  have lim : tap a*31+0 < B := by
    have le : tap a ≤ scalarMask := Nat.and_le_right
    exact Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul_right 31 le) (Nat.le_refl _))
      (by decide : scalarMask*31+0 < B)
  have hd := digit_lin (tap a) hx (bound_zero 0) lim i
  simp only [digit_nil, Nat.add_zero] at hd
  have lim' : digit x i*31+0 < R := by
    exact Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul_right 31 (hx i)) (Nat.le_refl _))
      (by decide : 31*31+0 < R)
  have hm := cell_lin (digit x i) (small_mask a maskSmall) small_zero lim' j
  have hz : cell 0 j = 0 := by simp [cell]
  rw [Nat.add_zero, hz, Nat.add_zero] at hm
  rw [readCell _ _ _ hj, hd, Nat.mul_comm]
  exact hm.trans (Nat.mul_comm _ _)

theorem tapSmall {x : ℕ} (hx : Bound x 31) (a : ℕ) : Small (tap a*x) 961 := by
  intro i
  let j := i%4
  have hj : j < 4 := Nat.mod_lt _ (by decide)
  have e : i = 4*(i/4)+j := by dsimp [j]; omega
  rw [e, distribute hx a _ _ hj]
  exact Nat.mul_le_mul (small_mask a maskSmall j) (hx _)

def fourDot {A : Type} [CommRing A] (f : ℕ → A) (x d j : ℕ) : A :=
  ∑ i : Fin d, (cell x (4*i.val+j) : A)*f i.val

def Zero (s : Scheme) (z : ℕ) : Prop :=
  ∀ {A : Type} [CommRing A], (s.p : A) = 0 → ∀ x : ℕ → A,
    (∀ raw ∈ s.orig, evalSPoly s.n x (unpackSPoly s.fuel raw) = 0) →
      ∀ j, j < 4 → fourDot (s.basis x) z s.dim j = 0

variable {s : Scheme} {x y u v : ℕ}

theorem zero0 (s : Scheme) : Zero s 0 := by
  intro A _ _ a _ j _
  simp [fourDot, cell]

theorem tapZero (hx : Bound x 31) (h : Good s x) (a : ℕ) : Zero s (tap a*x) := by
  intro A _ hp b ho j hj
  calc
    _ = (cell (tap a) j : A)*dot (s.basis b) x s.dim := by
      rw [dot_sum, Finset.mul_sum]
      unfold fourDot
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [distribute hx _ _ _ hj,Nat.cast_mul,mul_assoc]
    _ = 0 := by rw [h.2 hp b ho, mul_zero]

theorem sumSmall (hx : Small x u) (hy : Small y v) (lim : u+v < R) :
    Small (x+y) (u+v) := by
  simpa only [one_mul] using small_lin 1 hx hy (by rwa [one_mul])

theorem sumZero (hx : Small x u) (hy : Small y v) (lim : u+v < R)
    (ha : Zero s x) (hb : Zero s y) : Zero s (x+y) := by
  intro A _ hp b ho j hj
  have step : ∀ i, cell (x+y) i = cell x i + cell y i := by
    intro i
    simpa only [one_mul] using cell_lin 1 hx hy (by rwa [one_mul]) i
  have e : fourDot (s.basis b) (x+y) s.dim j =
      fourDot (s.basis b) x s.dim j + fourDot (s.basis b) y s.dim j := by
    simp only [fourDot, step, Nat.cast_add, add_mul, Finset.sum_add_distrib]
  rw [e, ha hp b ho j hj, hb hp b ho j hj, zero_add]

def ValidCells (s : Scheme) (xs : List ℕ) :=
  ∀ x ∈ xs, Bound x 31 ∧ Good s x

structure Batch (s : Scheme) where
  values : List ℕ
  length : values.length ≤ 64
  valid : ValidCells s values

theorem empty (s : Scheme) : ValidCells s [] := by
  intro _ h
  cases h

theorem push {xs : List ℕ} (hx : Bound x 31) (hg : Good s x) (ht : ValidCells s xs) :
    ValidCells s (x::xs) := by
  intro z hz
  rcases List.mem_cons.mp hz with rfl | h
  · exact ⟨hx,hg⟩
  · exact ht z h

def wave : ℕ → List ℕ → ℕ
  | _, [] => 0
  | a, t::ts => tap a * t + wave (a >>> 64) ts

theorem waveSound {xs : List ℕ} (h : ValidCells s xs) (hl : xs.length ≤ 64) (a : ℕ) :
    Small (wave a xs) (xs.length * 961) ∧ Zero s (wave a xs) := by
  induction xs generalizing a with
  | nil =>
    rw [wave, List.length_nil, Nat.zero_mul]
    exact ⟨small_zero,zero0 s⟩
  | cons t ts ih =>
    obtain ⟨ht,hg⟩ := h t (List.mem_cons_self ..)
    rw [List.length_cons] at hl
    obtain ⟨hb,hz⟩ := ih (fun z e => h z (List.mem_cons_of_mem _ e))
      (by omega) (a >>> 64)
    have lim : 961+ts.length*961 < R := by unfold R; omega
    rw [wave, List.length_cons, show (ts.length+1)*961 = 961+ts.length*961 by omega]
    exact ⟨sumSmall (tapSmall ht a) hb lim,
      sumZero (tapSmall ht a) hb lim (tapZero ht hg a) hz⟩

#print axioms readCell
#print axioms distribute
#print axioms tapZero
#print axioms sumZero
#print axioms waveSound
end MultiplicationBudget.BReflection.TransferWide.Packet.Four
