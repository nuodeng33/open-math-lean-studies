import MinorSpread

namespace MinorSelection

def cap (x : ℤ) : ℤ := max x 0
def level (x : ℤ) : ℤ := if 0 ≤ x then 1 else 0
def tri (x : ℤ) : ℤ := cap x * (cap x + 1)

theorem cap_step (x : ℤ) : cap (x+1) = cap x + level x := by
  unfold cap level
  split <;> omega

theorem tri_step (x : ℤ) : tri (x+1) = tri x + 2*cap (x+1) := by
  by_cases hs : 0 ≤ x
  · unfold tri cap
    rw [max_eq_left hs, max_eq_left (show 0 ≤ x+1 by omega)]
    ring
  · have hu : x+1 ≤ 0 := by omega
    simp [tri, cap, max_eq_right hu, max_eq_right (show x ≤ 0 by omega)]

theorem count (x : ℤ) (t : ℕ) :
    total (fun i => level (x+i)) t = cap (x+t) - cap x := by
  induction t with
  | zero => simp [total]
  | succ t ih =>
    rw [total, ih]
    push_cast
    rw [← add_assoc, cap_step]
    omega

theorem series (x : ℤ) (t : ℕ) :
    2 * total (fun i => cap (x+i+1)) t = tri (x+t) - tri x := by
  induction t with
  | zero => simp [total]
  | succ t ih =>
    rw [total, mul_add, ih]
    push_cast
    rw [← add_assoc, tri_step]
    omega

structure Slots where
  width : ℕ
  deg : Seq

def Slots.sum (z : Slots) := total z.deg z.width
def Slots.cost (z : Slots) := spread z.deg z.width
def Slots.range (z : Slots) (lo : ℤ) (t : ℕ) :=
  ∀ i < z.width, lo+z.deg i ≤ 0 ∧ 0 ≤ lo+z.deg i+t
def Slots.active (z : Slots) (s : ℤ) :=
  total (fun i => level (s+z.deg i)) z.width
def Slots.dimension (z : Slots) (s : ℤ) :=
  total (fun i => cap (s+z.deg i+1)) z.width

theorem fold_add (f g : Seq) (n : ℕ) :
    total (fun i => f i + g i) n = total f n + total g n := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    simp only [total]
    rw [ih]
    omega

theorem fold_sub (f g : Seq) (n : ℕ) :
    total (fun i => f i - g i) n = total f n - total g n := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    simp only [total]
    rw [ih]
    omega

theorem sum_le {f g : Seq} (n : ℕ) (h : ∀ i < n, f i ≤ g i) :
    total f n ≤ total g n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    simp only [total]
    exact add_le_add (ih fun i hi => h i (by omega)) (h n (by omega))

theorem active_sum (z : Slots) (lo : ℤ) (t : ℕ) (h : z.range lo t) :
    total (fun i => z.active (lo+i)) t = z.width*(lo+t) + z.sum := by
  rcases z with ⟨n,f⟩
  simp only [Slots.range, Slots.active, Slots.sum] at *
  induction n with
  | zero =>
    have aux (k : ℕ) : total (fun _ => 0) k = 0 := by
      induction k <;> simp_all [total]
    simp [total, aux]
  | succ n ih =>
    have hn := h n (by omega)
    simp only [total]
    rw [fold_add, ih (fun i hi => h i (by omega))]
    have hfn (j : ℕ) : lo+j+f n = lo+f n+j := by omega
    simp_rw [hfn]
    rw [count, show cap (lo+f n) = 0 by unfold cap; omega,
      show cap (lo+f n+t) = lo+f n+t by unfold cap; omega]
    push_cast
    ring

theorem dimension_sum (z : Slots) (lo : ℤ) (t : ℕ) (h : z.range lo t) :
    2*total (fun i => z.dimension (lo+i)) t =
      z.width*(lo+t)*(lo+t+1) + 2*(lo+t)*z.sum + z.cost := by
  rcases z with ⟨n,f⟩
  simp only [Slots.range, Slots.dimension, Slots.sum, Slots.cost, spread] at *
  induction n with
  | zero =>
    have aux (k : ℕ) : total (fun _ => 0) k = 0 := by
      induction k <;> simp_all [total]
    simp [total, aux]
  | succ n ih =>
    have hn := h n (by omega)
    simp only [total]
    rw [fold_add, mul_add, ih (fun i hi => h i (by omega))]
    have hfn (j : ℕ) : lo+j+f n = lo+f n+j := by omega
    simp_rw [hfn]
    rw [series]
    unfold tri
    rw [show cap (lo+f n) = 0 by unfold cap; omega,
      show cap (lo+f n+t) = lo+f n+t by unfold cap; omega]
    push_cast
    ring

end MinorSelection
