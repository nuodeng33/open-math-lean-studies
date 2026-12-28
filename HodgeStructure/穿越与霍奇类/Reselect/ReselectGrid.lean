import ReselectTail

open Finset
open scoped Classical
noncomputable section
namespace Reselection

open PoleSequence (large_mul)

variable {z : ℕ → ℝ} {α : ℝ} {L Q : ℕ} {j p : ℕ → ℕ}

def lattice (α : ℝ) (i : ℕ) := (⌈α*i⌉₊:ℝ)/i

theorem Tail.rational (h : Tail z j p Q L α) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ b < 2*L ∧ α*b=a := by
  let s := (range (2*L)).erase 0
  have hl := h.size
  have hne : s.Nonempty := ⟨1,mem_erase.mpr ⟨by decide,mem_range.mpr (by omega)⟩⟩
  obtain ⟨b,hb,hmin⟩ := s.exists_min_image (lattice α) hne
  have hp := Nat.pos_of_ne_zero (mem_erase.mp hb).1
  have h₂ := mem_range.mp (mem_erase.mp hb).2
  let μ := lattice α b
  have hμ : α ≤ μ :=
    (le_div_iff₀ (Nat.cast_pos.mpr hp)).mpr (Nat.le_ceil _)
  obtain ⟨N,hN,hr⟩ := h.prepare (3*L)
  have hu (n : ℕ) (hn : N ≤ n) :
      μ*j (n+L) - p (n+L) ≤ μ*j n - p n := by
    obtain ⟨hi,_,he⟩ := h.step hN hr hn (le_refl (n+L)) (by omega)
    have h₃ := h.position n (by omega)
    have h₄ := h.position (n+L) (by omega)
    have hk := hmin (j (n+L)-j n) (mem_erase.mpr ⟨by omega,mem_range.mpr (by omega)⟩)
    have hj : μ*((j (n+L)-j n:ℕ):ℝ) ≤ (⌈α*(j (n+L)-j n:ℕ)⌉₊:ℝ) :=
      (le_div_iff₀ (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hi))).mp hk
    rw [Nat.cast_sub hi.le] at hj he
    linarith
  have e (q : ℕ) :
      μ*j (N+q*L) - p (N+q*L) ≤ μ*j N-p N := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul,← Nat.add_assoc]
      exact (hu _ (by omega)).trans ih
  have hh : μ ≤ α := by
    by_contra! hgt
    obtain ⟨m,hm⟩ := large_mul (sub_pos.mpr hgt) (μ*j N-p N)
    let i := N+(m+1)*L
    have hq : Q ≤ i := by unfold i;omega
    have hi := h.position i hq
    have hle : m < j i := by
      have h₀ := Nat.le_mul_of_pos_right m hl
      unfold i at *
      rw [Nat.succ_mul] at hi ⊢
      omega
    have hx := mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hle) (sub_pos.mpr hgt)
    have hf := mul_le_mul_of_nonneg_right (h.below i hq).le (Nat.cast_nonneg (j i))
    rw [h.ratio _ hq] at hf
    have hy : μ*j i-p i ≤ μ*j N-p N := e (m+1)
    linarith
  refine ⟨⌈α*b⌉₊,b,Nat.ceil_pos.mpr (mul_pos h.positive (Nat.cast_pos.mpr hp)),hp,h₂,?_⟩
  exact (eq_div_iff (Nat.cast_pos.mpr hp).ne').mp (le_antisymm hμ hh)

end Reselection
end
