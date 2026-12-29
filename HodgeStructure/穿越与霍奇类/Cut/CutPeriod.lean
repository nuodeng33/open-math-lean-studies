import CutExtension

noncomputable section
namespace Dyad
variable {G H : Type} [AddCommGroup G] [AddCommGroup H]
variable {ι : Type} [Fintype ι]
variable {x : ι → ℕ → G} {y : ι → ℕ → H} {P : Prop} {t : ℕ}

variable {L : Type} [AddCommGroup L]
variable {O : AddSubgroup L} {a : ι → L} {w : L} {u : L →+ ℤ}
variable {π : L →+ H}

def weighted (a : ι → L) (z : ι → ℤ) := ∑ i, z i • a i

structure PeriodInput (P : Prop) (t : ℕ) (x : ι → ℕ → G)
    (O : AddSubgroup L) (a : ι → L) (w : L) (π : L →+ H) (u : L →+ ℤ) : Prop where
  chains : ∀ i, Chain (x i)
  start : SumBefore P t x
  modTwo : ∀ l, (2:ℤ) • π l = 0
  shortest : Minimal (O.map π) (fun i => π (a i)) (π w)
  compare : ∀ n z, row x n z = 0 → ∃ (b c : L) (k : ℤ),
      b ∈ O ∧ (k ≠ 0 → P) ∧
          weighted a z = b + k • w + (2:ℤ)^(n+1) • c
  plain : ∀ b ∈ O, u b = 0
  slots : ∀ i, u (a i) = 0
  exact : ∃ v : ℤ, u w = (2:ℤ)^t * v ∧ v % 2 = 1

theorem cancelPeriod {k v c : ℤ} (hv : v % 2 = 1)
    (h : 0 = k * (2^t * v) + 2^(t+1) * c) : (2:ℤ) ∣ k := by
  have hn : (2:ℤ)^t ≠ 0 := by positivity
  have hi : (2:ℤ)^t * (k*v+2*c) = 0 := by rw [h]; ring
  have hk := (mul_eq_zero.mp hi).resolve_left hn
  have ho : 2 ∣ k*v := by omega
  obtain ⟨j,hj⟩ := ho
  have hv' : v = 2 * (v/2) + 1 := by omega
  exact ⟨j - k*(v/2),by rw [mul_sub,←hj]; nth_rw 1 [hv']; ring⟩

theorem periodEven (h : PeriodInput P t x O a w π u) {z : ι → ℤ} {b c : L}
    {k : ℤ} (hb : b ∈ O)
    (he : weighted a z = b + k • w + (2:ℤ)^(t+1) • c) : (2:ℤ) ∣ k := by
  obtain ⟨v,hv,ho⟩ := h.exact
  have hz : u (weighted a z) = 0 := by simp [weighted,map_sum,h.slots]
  rw [he,map_add,map_add,map_zsmul,map_zsmul,h.plain b hb,hv,zero_add,
    zsmul_eq_mul,zsmul_eq_mul] at hz
  exact cancelPeriod ho hz.symm

end Dyad
