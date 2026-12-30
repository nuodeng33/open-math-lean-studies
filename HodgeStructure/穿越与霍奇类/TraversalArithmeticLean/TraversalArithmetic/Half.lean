import TraversalArithmetic.Height
import TraversalArithmetic.Residues

namespace TraversalArithmetic
open Finset

theorem common_from_zero {I : Type*} [Fintype I] {x c : I → ℤ}
    (hz : reading x c = 0) (hc : ∀ i, c i ≠ 0) (hs : Apart c)
    (hx : normSum x ≤ 4) (hne : ∃ i, x i ≠ 0) : ∃ i, x i%2≠0 := by
  classical
  by_contra! he
  obtain ⟨i,hi⟩ := hne
  unfold reading at hz
  unfold normSum at hx
  rw [← sum_erase_add _ _ (mem_univ i)] at hx hz
  have hj : ∃ j ∈ univ.erase i, x j ≠ 0 := by
    by_contra! h
    have h0 : (∑ j ∈ univ.erase i, x j * c j) = 0 :=
      sum_eq_zero (fun j hj => by rw [h j hj,zero_mul])
    rw [h0, zero_add] at hz
    exact mul_ne_zero hi (hc i) hz
  obtain ⟨j,hj,hj'⟩ := hj
  have hji := (mem_erase.mp hj).1
  rw [← sum_erase_add _ _ hj] at hx hz
  let R := (univ.erase i).erase j
  change (∑ k ∈ R, |x k|) + |x j| + |x i| ≤ 4 at hx
  have h0 : 0 ≤ ∑ k ∈ R, |x k| := sum_nonneg (fun _ _ => abs_nonneg _)
  have h₁ : 2 ≤ |x i| := by have h := he i; rw [abs_eq_max_neg]; omega
  have h₂ : 2 ≤ |x j| := by have h := he j; rw [abs_eq_max_neg]; omega
  have h₃ : (∑ k ∈ R, x k * c k) = 0 := by
    apply sum_eq_zero
    intro k hk
    have hs₀ : |x k| ≤ ∑ a ∈ R, |x a| :=
      single_le_sum (f:=fun a => |x a|) (fun _ _ => abs_nonneg _) hk
    have hk' : x k = 0 := abs_eq_zero.mp (by have hpos:=abs_nonneg (x k); omega)
    rw [hk',zero_mul]
  rw [h₃, zero_add] at hz
  have hq := congrArg abs (eq_neg_of_add_eq_zero_left hz)
  rw [abs_neg,abs_mul,abs_mul,show |x i|=2 by omega,show |x j|=2 by omega] at hq
  exact hji (hs j i (abs_eq_abs.mp (by omega)))

def baseOdd (k : ℕ) (i : Fin (2^k)) : ℕ := 5^i.val % Modulus k

theorem base_lt (k : ℕ) (i : Fin (2^k)) : baseOdd k i < Modulus k :=
  Nat.mod_lt _ (modulus_pos _)

theorem base_four (k : ℕ) (i : Fin (2^k)) : baseOdd k i % 4 = 1 :=
  five_modulus_mod_four _ _

def halfSize (k : ℕ) : ℤ := (↑(2^k : ℕ)) * 2

theorem halfSize_pos (k : ℕ) : 0 < halfSize k := by
  have h : 0 < (2:ℕ)^k := pow_pos (by decide) _
  unfold halfSize
  omega

theorem size_eq (k : ℕ) : (↑(Modulus k) : ℤ) = 2*halfSize k := by
  rw [modulus_eq,Int.natCast_mul,halfSize]
  omega

def halfWave (k : ℕ) (t : Input 2) (i : Fin (2^k)) : ℤ :=
  ↑((baseOdd k i)*t.val % Modulus k) - halfSize k

theorem half_residue (k : ℕ) (t : Input 2) (i : Fin (2^k)) :
    (baseOdd k i * t.val % Modulus k)%4 = t.val%4 := by
  rw [Nat.mod_mod_of_dvd _ (show 4 ∣ Modulus k by rw [modulus_eq]; exact dvd_mul_left _ _),
    Nat.mul_mod, base_four,one_mul,Nat.mod_mod]

theorem half_odd (k : ℕ) (t : Input 2) (i : Fin (2^k)) :
    halfWave k t i%2=1 := by
  have h := half_residue k t i
  have h₁ := t.property
  unfold halfWave halfSize
  omega

theorem half_bound (k : ℕ) (t : Input 2) (i : Fin (2^k)) :
    |halfWave k t i| < halfSize k := by
  have h := half_residue k t i
  have h₁ := t.property
  have h₂ := Nat.mod_lt (baseOdd k i*t.val) (modulus_pos k)
  have hs := size_eq k
  rw [halfWave,abs_lt]
  constructor <;> omega

theorem half_apart (k : ℕ) (t : Input 2) : Apart (halfWave k t) := by
  intro i j h
  rcases h with h | h
  · unfold halfWave at h
    have ht : (Modulus k).Coprime t.val :=
      (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by have h':=t.property; omega))).pow_left _
    have hm := Nat.ModEq.cancel_right_of_coprime ht
      (show baseOdd k i*t.val ≡ baseOdd k j*t.val [MOD Modulus k] from
        by unfold Nat.ModEq; omega)
    unfold Nat.ModEq at hm
    rw [Nat.mod_eq_of_lt (base_lt k i),Nat.mod_eq_of_lt (base_lt k j)] at hm
    apply index_injective k
    apply Fin.ext
    exact congrArg (fun x : ℕ => x/4) hm
  · have hi := half_residue k t i
    have hj := half_residue k t j
    have ht := t.property
    unfold halfWave halfSize at h
    omega

theorem residue_independent_fin (k : ℕ) (c : Fin (2^k) → Bit) (b : Bit)
    (h : ∀ t, ∑ i, c i * Column k (baseOdd k i) t = b) : ∀ i, c i=0 := by
  let u := fun i => if hi : i < 2^k then c ⟨i,hi⟩ else 0
  have he (t : ℕ) : ∑ i ∈ range (2^k), u i * Column k (5^i % Modulus k) t = b := by
    rw [← Fin.sum_univ_eq_sum_range]
    simpa [u,baseOdd] using h t
  intro i
  simpa [u] using residue_independent k u b he i.val i.isLt

end TraversalArithmetic
