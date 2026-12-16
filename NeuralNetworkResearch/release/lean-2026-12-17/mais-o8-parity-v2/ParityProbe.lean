import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Appendix A, L = 827. At an endpoint tied at both the probe and a
training site, a decreasing-coin, increasing-price slope has the form a/b
with 1 ≤ b ≤ 827. The arithmetic argument does not need reduced fractions. -/
namespace MAIS.CoinLine.Parity

private theorem thin (t b m : ℕ) (hb : b ≤ 827)
    (l : 113*b < 1361*t) (r : 1361*t ≤ 114*b)
    (hm : b+48*t = 827*m) : False := by
  have ht : t ≤ 69 := by omega
  have hm' : m ≤ 5 := by omega
  have h1 : 93451*m < 6785*t := by omega
  have h2 : 6833*t ≤ 94278*m := by omega
  clear * - hm' h1 h2
  interval_cases m <;> omega

private theorem special227 (a b : ℕ) (hb : b ≤ 827)
    (lo : 227*b < 413*b - 827*a)
    (hi : 413*b - 827*a ≤ 228*b)
    (div : 1361 ∣ 2 * (413*b - 827*a) - 228*b) : False := by
  obtain ⟨k,hk⟩ := div
  let t := k/2
  have eq : 299*b = 827*a + 1361*t := by unfold t; omega
  have hc : Nat.Coprime 827 299 := by decide
  have di : 827 ∣ b+48*t := by
    apply hc.dvd_of_dvd_mul_left
    refine ⟨a+19*t, ?_⟩
    rw [Nat.mul_add,eq]
    ring
  obtain ⟨m,hm⟩ := di
  apply thin t b m hb _ _ hm
  · unfold t; clear * - lo hk hi; omega
  · unfold t; clear * - lo hk hi; omega

private theorem specialD (n a b : ℕ) (hnb : n ≤ 412) (hb : b ≤ 827)
    (lo : n*b < 413*b - 827*a) (hi : 413*b - 827*a ≤ (n+1)*b)
    (eq : 2*(413*b - 827*a) - (n+1)*b = 308947) : False := by
  rw [Nat.add_mul, one_mul] at hi eq
  have h : 373 ≤ n := by
    by_contra! hl
    have : n*b ≤ 372*827 := Nat.mul_le_mul (by omega) hb
    omega
  have h1 : b = 2*a+748 ∨ b = 2*a+749 ∨ b = 2*a+750 := by omega
  have hbodd : ¬ 2 ∣ b := by
    rintro ⟨k,hk⟩
    have he : n*b = 2*(n*k) := by rw [hk]; ring
    omega
  have hb' : b = 2*a+749 := by omega
  have hD : (n+2) ∣ 310476 := by
    refine ⟨b,?_⟩
    rw [Nat.add_mul]
    omega
  have hc : ∀ i : Fin 40, ¬ i.val+375 ∣ 310476 := by decide
  have hne := hc ⟨n-373,by omega⟩
  have he : n-373+375 = n+2 := by omega
  apply hne
  change n-373+375 ∣ 310476
  rw [he]; exact hD

theorem no_probe_tie_divisibility (n a b : ℕ)
    (hn : 0 < n) (ha : 0 < a) (hb : b ≤ 827)
    (lo : n*b < 413*b - 827*a) (hi : 413*b - 827*a ≤ (n+1)*b)
    (hd : 308947 ∣ n * (2*(413*b - 827*a) - (n+1)*b)) : False := by
  have hnb : n ≤ 412 := by
    by_contra! hh
    have := Nat.mul_le_mul_right b (show 413 ≤ n by omega)
    omega
  have h13 : Nat.Prime 1361 := by norm_num
  have h2 : Nat.Prime 227 := by norm_num
  let F := 2*(413*b - 827*a) - (n+1)*b
  have hd13 : 1361 ∣ F := by
    rcases h13.dvd_mul.mp (show 1361 ∣ n*F from dvd_trans (by norm_num : 1361 ∣ 308947) hd)
      with h|h
    · have := Nat.le_of_dvd hn h
      omega
    · exact h
  rcases h2.dvd_mul.mp (show 227 ∣ n*F from dvd_trans (by norm_num : 227 ∣ 308947) hd)
      with h|h
  · obtain ⟨k,hk⟩ := h
    have he : n = 227 := by omega
    subst he
    exact special227 a b hb lo hi hd13
  · have hD : 308947 ∣ F := by
      have hh : Nat.Coprime 227 1361 := by decide
      exact hh.mul_dvd_of_dvd_of_dvd h hd13
    obtain ⟨k,hk⟩ := hD
    have hFB : F ≤ 413*827 := by
      have := Nat.mul_le_mul (show n+1 ≤ 413 by omega) hb
      unfold F
      omega
    have hpos : 0 < F := by
      unfold F
      rw [Nat.add_mul,one_mul]
      have : b ≤ n*b := Nat.le_mul_of_pos_left b hn
      omega
    have he : F = 308947 := by omega
    exact specialD n a b hnb hb lo hi he

end MAIS.CoinLine.Parity
