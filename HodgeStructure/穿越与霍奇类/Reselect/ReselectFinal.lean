import ReselectSharp

open Finset
open scoped Classical
noncomputable section
namespace Reselection

open PoleSequence (large_mul)

variable {A : ℕ → Set (ℕ → ℕ)} {Q L D : ℕ} {n m : ℕ} {f : ℕ → ℕ}


namespace Family

/-- The fee minimizer and the ratio minimizer can be different objects. -/
theorem tube (h : Family A Q L D) :
    ∃ a b H N : ℕ, 0 < a ∧ 0 < b ∧ b ≤ L ∧ 0 < H ∧
      target A Q = (a:ℝ)/b ∧
      (∀ ε : ℝ, 0 < ε → ∃ T, ∀ n ≥ T, |n*(target A Q-best A n) - (H:ℝ)/b| < ε) ∧
      ∀ n ≥ N,
        b*cheapest A n+H ≤ a*n ∧ a*n ≤ b*cheapest A n+H+a*(L-1) ∧
        ∃ j : ℕ, 0 < j ∧ j ≤ n ∧ n < j + L ∧ (b:ℝ)*best A n*j + H = (a:ℝ)*j := by
  obtain ⟨j,p,t⟩ := h.tail
  obtain ⟨a,b,H,M,ha,hb,hbl,he,hH,hM,hm⟩ := t.sharp
  refine ⟨a,b,H,M+L,ha,hb,hbl,hH,(eq_div_iff (Nat.cast_pos.mpr hb).ne').mpr he,
    t.scaled_limit hb he hM hm,?_⟩
  intro n hn
  have hq : Q ≤ n := by omega
  obtain ⟨hj,hj',hj''⟩ := t.position n hq
  have hh : (b:ℝ)*best A n*j n+H = (a:ℝ)*j n := by
    rw [mul_assoc,t.ratio n hq]
    exact_mod_cast hm n (by omega)
  have hδ : (b:ℝ)*best A n ≤ a := by
    rw [← he, mul_comm (target A Q)]
    exact mul_le_mul_of_nonneg_left (t.below n hq).le (Nat.cast_nonneg _)
  have hu := mul_le_mul_of_nonneg_left (h.upper hq) (Nat.cast_nonneg (α := ℝ) b)
  have hi := mul_le_mul_of_nonneg_right hδ
    (sub_nonneg.mpr (Nat.cast_le.mpr hj' : (j n:ℝ) ≤ n))
  have up : (b:ℝ)*cheapest A n+H ≤ (a:ℝ)*n := by linarith
  let i := n-(L-1)
  have hil : i+(L-1) = n := Nat.sub_add_cancel (by omega)
  have hit : i ≤ j n := by omega
  have hl := mul_le_mul_of_nonneg_left (h.lower (n := n) hq (i := i) (by omega))
    (Nat.cast_nonneg (α := ℝ) b)
  have hs := mul_le_mul_of_nonneg_right hδ
    (sub_nonneg.mpr (Nat.cast_le.mpr hit : (i:ℝ) ≤ j n))
  have lo : (a:ℝ)*i ≤ (b:ℝ)*cheapest A n+H := by linarith
  have lo' : a*i ≤ b*cheapest A n+H := by exact_mod_cast lo
  have ll := Nat.add_le_add_right lo' (a*(L-1))
  rw [← Nat.mul_add,hil] at ll
  exact ⟨by exact_mod_cast up,ll,j n,hj,hj',hj'',hh⟩

end Family

end Reselection
end
