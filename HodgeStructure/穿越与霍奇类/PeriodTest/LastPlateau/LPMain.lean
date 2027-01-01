import LPChoice

namespace LastPlateau

theorem envelope {a : ℕ → ℕ} {N : ℕ} (h : Stable a)
    (ha : ∀ i < N, 0 < a i) (he : a N = 0)
    {δ M L : ℝ} (hd : 0 < δ) (hδ : mass a N = δ) (hM : moment a N = M)
    (hL : 0 ≤ L) (hs : δ ≤ L^2) (hm : L*δ < M) :
    ∃ k < N, Hit a k ∧ (∀ j, k < j → j < N → ¬ Hit a j) ∧ (a k : ℝ) < L ∧
           2*(a k : ℝ)*M ≤ δ^2+(a k : ℝ)*(a k-2)*δ := by
  obtain ⟨k,hk,hh,ht⟩ := last_hit (witness h ha he hL (by rw [hδ]; exact hs)
    (by rw [hδ,hM]; exact hm))
  obtain ⟨hn,hh',he',hf⟩ := partition h ha he hk hh ht
  let n := k+2
  let s := a k
  let z := N-n
  let b := fun i ↦ a (n+i)
  have hs' : 0 < (s : ℝ) := Nat.cast_pos.mpr hh.1
  have hk' : s ≤ k := hh.2.1
  have hr : (s : ℝ) ≤ n-1 := by
    have : (s : ℝ)+1 ≤ n := by
      exact_mod_cast (show s+1 ≤ n by unfold n; omega)
    linarith
  have hsn : s ≤ n := by unfold n; omega
  obtain ⟨hc,hp⟩ := front a s n hsn hh'
  obtain ⟨hl,-,hz,ht'⟩ := fall b z hf
  have hl' : b 0 < s := he'
  have hsz : (z : ℝ)+1 ≤ s := by exact_mod_cast (show z+1 ≤ s by omega)
  have hz' : 0 ≤ (z : ℝ) := Nat.cast_nonneg _
  have hx := split a n z
  rw [show n+z=N by unfold z n; omega,hδ,hM] at hx
  change δ = mass a n + mass b z ∧
    M = moment a n + n*mass b z + moment b z at hx
  have hc' : 2*(s : ℝ)*(n-1+1) - s*(s-1 : ℝ)+2*mass b z ≤ 2*δ := by
    linarith only [hc,hx.1]
  have hp' : 6*M ≤ 6*(n-1 : ℝ)*δ-3*(s : ℝ)*(n-1)*(n-1-s+2)-
      s*(s-1 : ℝ)*(s-2)+6*(moment b z+mass b z) := by
    rw [hx.1,hx.2]
    linarith only [hp]
  refine ⟨k,hk,hh,ht,?_,sharp δ M s (n-1) z _ _ hs' hz' hsz hc' hz ht' hp'⟩
  exact lt_of_not_ge fun hw ↦ hm.not_ge
    (wide δ L M s (n-1) z _ _ hs' hz' hL hd.le hs hr hw hc' hz ht' hp')

theorem geometric (a : ℕ → ℕ) (N : ℕ) (d dim : ℝ)
    (h : Stable a) (ha : ∀ i < N, 0 < a i) (he : a N = 0)
    (hd : 4*dim < d) (hN : 0 ≤ dim) (hδ : 0 < mass a N)
    (hsmall : 4*mass a N < (d-4*dim)^2)
    (hgenus : (d-2*dim+3)*mass a N ≤ 2*moment a N) :
    ∃ k < N, Hit a k ∧ (∀ j, k < j → j < N → ¬ Hit a j) ∧
      2*(a k : ℝ) < d - 4*dim ∧
      (a k : ℝ)*(d-2*dim+5-a k) ≤ mass a N ∧
      (a k : ℝ)*(a k+2*dim) < mass a N ∧
      d*(a k : ℝ) < 2*mass a N := by
  let L := (d-4*dim)/2
  have hL : 0 ≤ L := by unfold L; linarith
  have h₁ : mass a N ≤ L^2 := by unfold L; linarith only [hsmall]
  have h₂ : L*mass a N < moment a N := by
    unfold L
    linarith only [hgenus,hδ,mul_nonneg hN hδ.le]
  obtain ⟨k,hk,hh,ht,hs,hq⟩ := envelope h ha he hδ rfl rfl hL h₁ h₂
  have hs' : 2*(a k : ℝ) < d-4*dim := by unfold L at hs; linarith
  have hs₀ : 0 < (a k : ℝ) := Nat.cast_pos.mpr hh.1
  have hl : (a k : ℝ)*(d-2*dim+5-a k) ≤ mass a N := by
    apply le_of_mul_le_mul_right _ hδ
    linarith only [mul_le_mul_of_nonneg_left hgenus hs₀.le,hq]
  refine ⟨k,hk,hh,ht,hs',hl,?_,?_⟩
  · linarith only [hl,mul_lt_mul_of_pos_left hs' hs₀,hs₀]
  · linarith only [hl,mul_lt_mul_of_pos_left hs' hs₀,hs₀]

end LastPlateau