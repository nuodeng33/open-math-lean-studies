import ReselectTube

open Finset
open scoped Classical
noncomputable section
namespace Reselection

open PoleSequence (large_mul)

variable {z : ℕ → ℝ} {α : ℝ} {L Q : ℕ} {j p : ℕ → ℕ}

/-- A direct epsilon form. No assumption that witnesses themselves
vary monotonically or extend to later orders. -/
theorem Tail.scaled_limit (t : Tail z j p Q L α)
    {a b H M : ℕ} (hb : 0 < b) (he : α*b = a) (hM : Q ≤ M)
    (hh : ∀ n ≥ M, b*p n+H = a*j n) (ε : ℝ) (hε : 0 < ε) :
    ∃ N, ∀ n ≥ N, |n*(α-z n) - (H:ℝ)/b| < ε := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.mpr t.size
  obtain ⟨s,hs,ht⟩ := t.close (α-ε/L) (sub_lt_self _ (div_pos hε hL))
  refine ⟨s+M,?_⟩
  intro n hn
  have hq : Q ≤ n := by omega
  obtain ⟨_,hj,hj'⟩ := t.position n hq
  have eq : (H:ℝ)/b = (j n:ℝ)*(α-z n) := by
    apply (div_eq_iff (Nat.cast_pos.mpr hb).ne').mpr
    have hx : (b:ℝ)*p n+H = (a:ℝ)*j n := by exact_mod_cast hh n (by omega)
    rw [← he,← t.ratio n hq] at hx
    linarith
  have ht' := ht.trans_le (t.up s hs n (by omega))
  have hr : α-z n < ε/L := by linarith
  have hs' : (n:ℝ) < (j n:ℝ) + L := by exact_mod_cast hj'
  have hl := (mul_lt_mul_of_pos_right (show (n:ℝ)-j n < L by linarith)
    (sub_pos.mpr (t.below _ hq))).trans_le ((mul_comm (L:ℝ) (α-z n)).le.trans
    ((lt_div_iff₀ hL).mp hr).le)
  rw [eq,← sub_mul,abs_of_nonneg (mul_nonneg
    (sub_nonneg.mpr (Nat.cast_le.mpr hj)) (sub_nonneg.mpr (t.below _ hq).le))]
  exact hl

theorem Family.converges {A : ℕ → Set (ℕ → ℕ)} {D : ℕ} (h : Family A Q L D) :
    ∃ H b : ℕ, 0 < H ∧ 0 < b ∧ b < 2*L ∧
      ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n ≥ N, |n*(target A Q-best A n) - (H:ℝ)/b| < ε := by
  obtain ⟨j,p,t⟩ := h.tail
  obtain ⟨_,b,H,_,_,hb,hl,he,hH,hM,hm⟩ := t.exact
  exact ⟨H,b,hH,hb,hl,t.scaled_limit hb he hM hm⟩

end Reselection
end
