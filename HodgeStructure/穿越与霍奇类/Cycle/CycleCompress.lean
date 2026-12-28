import CycleGains

open Finset
open scoped Classical
noncomputable section
namespace SpectralMenu.Renewal

variable {r e : ℕ}

/-- A power sum on those modes which have not yet been removed. -/
private def modeSum (F : Modes r) (S : Finset (Fin r)) (v : Fin r → ℂ) (n : ℕ) : ℂ :=
  ∑ i ∈ S, v i * (F.a i)^n

/-- A first difference with multiplier a removes exactly the chosen summand
from the index set. Other weights are allowed to vanish. -/
private theorem modeSum_erase (F : Modes r) (S : Finset (Fin r)) (v : Fin r → ℂ)
    (i : Fin r) (hi : i ∈ S) (n : ℕ) :
    modeSum F (S.erase i) (fun j => v j * (F.a j - F.a i)) n =
      modeSum F S v (n+1) - F.a i * modeSum F S v n := by
  unfold modeSum
  rw [sum_erase_eq_sub hi]
  simp only [sub_self, mul_zero, zero_mul, sub_zero]
  rw [mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  rw [pow_succ]
  ring

/-- Two distinct multipliers cannot both kill a pair with a nonzero entry. -/
private theorem keepPair (F : Modes r) (S : Finset (Fin r)) (hs : 1 < S.card)
    (u v : ℂ) (hp : u ≠ 0 ∨ v ≠ 0) :
    ∃ i ∈ S, v - F.a i * u ≠ 0 := by
  by_contra! h
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hs
  have h₁ := sub_eq_zero.mp (h i hi)
  have h₂ := sub_eq_zero.mp (h j hj)
  have hu : u = 0 := by
    by_contra hn
    exact hij (F.inj (mul_right_cancel₀ hn (h₁.symm.trans h₂)))
  rw [hu, mul_zero] at h₁
  exact hp.elim (fun hn => hn hu) (fun hn => hn h₁)

/-- Each elimination shortens the common zero windows by one, preserving
a nonzero reading in the distinguished window. -/
private theorem compressOn (F : Modes r) (Z : ℕ → Prop) (t g : ℕ)
    (S : Finset (Fin r)) (v : Fin r → ℂ) (hc : S.card = e + 2 + g)
    (hz : ∀ n, Z n → ∀ j ≤ g, modeSum F S v (n+j) = 0)
    (ht : ∃ j ≤ g, modeSum F S v (t+j) ≠ 0) :
    ∃ a w : Fin (e+2) → ℂ, (∀ i, a i ≠ 0) ∧
      (∀ n, Z n → (∑ i, w i * (a i)^n) = 0) ∧ (∑ i, w i * (a i)^t) ≠ 0 := by
  induction g generalizing S v with
  | zero =>
    let f : Fin (e+2) ≃ S := (Finset.equivFinOfCardEq (show S.card = e+2 by omega)).symm
    have heq (n : ℕ) :
        (∑ i, v (f i).val * (F.a (f i).val)^n) = modeSum F S v n := by
      unfold modeSum
      rw [← Finset.sum_coe_sort S]
      exact Fintype.sum_equiv f _ (fun i : S => v i.val * (F.a i.val)^n) (fun _ => rfl)
    refine ⟨fun i => F.a (f i).val, fun i => v (f i).val, fun i => F.nz _, ?_, ?_⟩
    · intro n hn
      exact (heq n).trans (hz n hn 0 le_rfl)
    obtain ⟨j, hj, hn⟩ := ht
    have hj0 : j = 0 := by omega
    subst j
    rw [heq]
    exact hn
  | succ g ih =>
    obtain ⟨j, hj, hn⟩ := ht
    let k := j-1
    have hk : k ≤ g := by unfold k; omega
    have hp : modeSum F S v (t+k) ≠ 0 ∨ modeSum F S v (t+k+1) ≠ 0 := by
      rcases Nat.eq_zero_or_pos j with h|h
      · left
        rwa [show t+k = t+j by unfold k; omega]
      right
      rwa [show t+k+1 = t+j by unfold k; omega]
    obtain ⟨i, hi, hkeep⟩ := keepPair F S (by omega) _ _ hp
    refine ih (S.erase i) (fun j => v j * (F.a j - F.a i)) ?_ ?_ ?_
    · rw [card_erase_of_mem hi]
      omega
    · intro n hZ l hl
      rw [modeSum_erase F S v i hi, Nat.add_assoc n l 1,
        hz n hZ (l+1) (by omega), hz n hZ l (by omega), mul_zero, sub_zero]
    refine ⟨k, hk, ?_⟩
    rwa [modeSum_erase F S v i hi]

/-- Any failed end condition can be separated from all successful ones
by a single power sum with only e+2 nonzero frequencies. -/
theorem compress (F : Modes r) (x : Profile r) (he : e < r-1) (t : ℕ)
    (ht : ¬ Ends F x e t) :
    ∃ a w : Fin (e+2) → ℂ, (∀ i, a i ≠ 0) ∧
      (∀ n, Ends F x e n → (∑ i, w i * (a i)^n) = 0) ∧
      (∑ i, w i * (a i)^t) ≠ 0 := by
  let g := r - (e+2)
  let v : Fin r → ℂ := fun i => x.val i * (F.a i)^(e+1)
  have hread (n j : ℕ) :
      modeSum F univ v (n+j) = read F x (n+(e+1+j)) := by
    rw [show n+(e+1+j) = e+1+(n+j) by omega]
    simp only [modeSum, v, read, pow_add, mul_assoc]
  refine compressOn (e := e) F (Ends F x e) t g univ v ?_ ?_ ?_
  · rw [card_univ, Fintype.card_fin]
    unfold g
    omega
  · intro n hz j hj
    rw [hread]
    exact hz (e+1+j) (by omega) (by unfold g at hj; omega)
  by_contra! h
  apply ht
  intro i hi hir
  have hj : i-(e+1) ≤ g := by unfold g; omega
  have h0 := h (i-(e+1)) hj
  rw [hread, Nat.add_sub_of_le (show e+1 ≤ i by omega)] at h0
  exact h0

end SpectralMenu.Renewal
end
