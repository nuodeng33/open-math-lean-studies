import TideEnergy

namespace ShortLevel
open Finset
noncomputable section
variable {n : ℕ} [NeZero n]

def atom (x : Vec n) := ∃ i, (x i=1 ∨ x i= -1) ∧ ∀ j, j ≠ i → x j=0

theorem squeeze {p a : ℚ} (hp : 3 ≤ p) (ha : 3 ≤ a) :
    0 < a*p^2-4 ∧ a*(p^2+2*p) < 2*(a*p^2-4) := by
  have h1 : 9 ≤ p^2 := by nlinarith
  have h2 : 3 ≤ p^2-2*p := by nlinarith
  constructor <;> nlinarith

theorem energy_limit {p a m : ℚ} {x : Vec n} (hp : 3 ≤ p) (ha : 3 ≤ a)
    (hm : 0<m) (hx : ∀ i, |x i| ≤ m) (hb : size (pressure p a x) ≤ a*(p^2+2*p)) :
    energy x < 2*m := by
  obtain ⟨h0,h1⟩ := squeeze hp ha
  apply lt_of_mul_lt_mul_left _ h0.le
  calc
    _ ≤ dot x (pressure p a x) := lower_pressure _ _ _
    _ ≤ m * size (pressure p a x) := dot_cost hx _
    _ < m * (2 * (a*p^2-4)) := mul_lt_mul_of_pos_left (hb.trans_lt h1) hm
    _ = _ := by ring

theorem atomic_energy {x : Vec n} (hx : ∀ i, whole (x i)) (i : ZMod n)
    (he : energy x < 2*|x i|) : atom x := by
  have h1 : (x i)^2 ≤ energy x :=
    single_le_sum (f:=fun j => (x j)^2) (fun _ _ => sq_nonneg _) (mem_univ i)
  have hi : x i = 1 ∨ x i= -1 := by
    obtain ⟨b,hb⟩ := hx i
    have ht : (x i)^2 < 2*|x i| := h1.trans_lt he
    rw [hb] at ht ⊢
    have hz : b^2 < 2*|b| := by exact_mod_cast ht
    have : |b|<2 := by nlinarith [sq_abs b]
    have : b=1 ∨ b= -1 := by
      have := abs_le.mp (show |b| ≤ 1 by omega)
      have h : b ≠ 0 := by intro h; subst b; norm_num at hz
      omega
    exact_mod_cast this
  refine ⟨i,hi,?_⟩
  intro j hj
  by_contra h
  have hv := whole_size (hx j) h
  have hl := sum_le_sum_of_subset_of_nonneg
    (f:=fun j => (x j)^2) (subset_univ ({j,i}:Finset (ZMod n))) (fun _ _ _ => sq_nonneg _)
  rw [sum_pair hj] at hl
  unfold energy at he
  have hw : 1 ≤ (x j)^2 := by nlinarith [sq_abs (x j)]
  rcases hi with hi|hi <;> rw [hi] at hl he <;> norm_num at hl he <;> linarith

theorem cutoff {p : ℕ} {a : ℚ} (hp : 3 ≤ p) (ha : 3 ≤ a)
    (hn : 9*(p:ℚ)^2 ≤ (n:ℚ)) {x : Vec n}
    (hx : ∀ j, whole (lap x j)) (hv : ∀ j, whole (weight p x j))
    (hb : size (pressure p a x) ≤ a*((p:ℚ)^2+2*p)) :
    x = 0 ∨ atom x := by
  have hp3 : 3 ≤ (p:ℚ) := by exact_mod_cast hp
  have h := recover_whole (by omega : 0 < p) hn (pressure_short hp3 ha _ hb) hx hv
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun j => |x j|) univ_nonempty
  have hm : ∀ j, |x j| ≤ |x i| := fun j => hi j (mem_univ _)
  rcases eq_or_lt_of_le (abs_nonneg (x i)) with he|he
  · left
    funext j
    exact abs_nonpos_iff.mp ((hm j).trans_eq he.symm)
  · exact Or.inr (atomic_energy h i (energy_limit hp3 ha he hm hb))

end
end ShortLevel
