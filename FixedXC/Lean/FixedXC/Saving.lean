module

public import FixedXC.Recursion
public import FixedXC.LinearHash
public import FixedXC.Peeling

/-! A power saving. Each level increases the selected row count by a
larger factor than the number of active signatures. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace FixedXC.Power

open PolygonXC

variable {r t m z n l : ℕ} {H : Fin m → Fin t → Fin z} {J : Type}

def source (r t : ℕ) := 4 * (splitFactor r t * rate t r)

theorem tree_piece (ht : 0 < t) (hr : 0 < r) (hh : Separates H r)
    (hsep : 8*(m*z*(r*r)) ≤ t) (hl : 1 ≤ l)
    (hn : (splitFactor r t * rate t r)^l ≤ n) (M : Fin n → J → ℝ) (hM : Model M r) :
    Piece M (2*2^l) := by
  obtain ⟨hm,P,hP⟩ := hM
  let k := rate t r ^ l
  have hk : 0 < k := pow_pos (rate_pos _ _) _
  obtain ⟨X,S,fx,fs,L,hx,hs,hfit⟩ := tree ht hr hh hk l
  rw [mul_pow] at hn
  obtain ⟨e,h⟩ := hfit n hn P
  have hw := h.width (M ∘ e) (fun _ => hm _) (fun j => by
    obtain ⟨c,hc⟩ := hP j
    exact ⟨c,fun _ => hc _⟩)
  refine pieceFrom e e.injective ?_ ?_ hw
  · rw [hx]
    exact Nat.mul_pos (pow_pos ht _) hk
  rw [hx,hs]
  have pow : 4 ≤ 4^l := by simpa using Nat.pow_le_pow_right (by decide : 0 < 4) hl
  calc
    _ = 4 * 2^l * (m*z*(r*r))^l * k := by unfold k; ring
    _ ≤ 4^l * 2^l * (m*z*(r*r))^l * k :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ pow))
    _ = (8*(m*z*(r*r)))^l * k := by rw [← mul_pow,← mul_pow, show 4 * 2 = (8:ℕ) by decide]
    _ ≤ t^l * k := Nat.mul_le_mul_right k (Nat.pow_le_pow_left hsep _)

theorem uniform_power (ht : 0 < t) (hr : 0 < r) (hh : Separates H r)
    (hsep : 8*(m*z*(r*r)) ≤ t) (l : ℕ) : Uniform r (2^l) (source r t ^ l) := by
  by_cases hl : 1 ≤ l
  · have hth : 2 * 2^l * (splitFactor r t * rate t r)^l ≤ source r t ^ l := by
      unfold source
      rw [mul_pow 4]
      refine Nat.mul_le_mul_right _ ?_
      rw [show (4:ℕ) = 2*2 by decide,mul_pow]
      exact Nat.mul_le_mul_right _ (by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hl)
    intro n hn
    exact uniform_of_piece (s := 2^l) (fun _ h _ M => tree_piece ht hr hh hsep hl h M)
      n (hth.trans hn)
  · have he : l = 0 := by omega
    subst l
    intro n _ J M hM
    refine ⟨n,by simp,fun i k => if i = k then 1 else 0,?_,fun j => ?_⟩
    · intro i k
      by_cases e : i = k <;> simp [e]
    exact ⟨fun i => M i j,fun _ => hM.1 _ _,fun i => by simp [ite_mul]⟩

/-- The factor depends only on the ordinary rank. -/
def multiplier (r : ℕ) := source r (lineArity r)

theorem geometric (r : ℕ) : ∀ l : ℕ, Uniform r (2^l) ((multiplier r)^l) := by
  by_cases hr : 0 < r
  · obtain ⟨m,z,ht,_,_,hsep,H,hh⟩ := hash_linear r hr
    exact uniform_power ht hr (H := H) hh hsep
  · have hz := Nat.eq_zero_of_not_pos hr
    subst r
    intro l n _ J M hM
    obtain ⟨_,P,h⟩ := hM
    refine ⟨0,by simp,fun _ _ => 0,fun _ _ => le_rfl,fun j => ?_⟩
    obtain ⟨c,hc⟩ := h j
    exact ⟨0,fun _ => le_rfl,fun i => by simp [hc,eval]⟩

end FixedXC.Power
