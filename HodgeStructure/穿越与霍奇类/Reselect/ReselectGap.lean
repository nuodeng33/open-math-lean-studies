import ReselectGrid

open Finset
open scoped Classical
noncomputable section
namespace Reselection

open PoleSequence (large_mul)

variable {z : ℕ → ℝ} {α : ℝ} {L Q : ℕ} {j p : ℕ → ℕ}

variable {a b : ℕ}

def gap (j p : ℕ → ℕ) (a b n : ℕ) := a*j n - b*p n

theorem Tail.below_line (h : Tail z j p Q L α) (hb : 0 < b) (he : α*b = a)
    {n : ℕ} (hn : Q ≤ n) : b*p n < a*j n := by
  have hh := mul_lt_mul_of_pos_right (h.below _ hn) (Nat.cast_pos.mpr (h.position _ hn).1)
  rw [h.ratio _ hn] at hh
  have h' : (b:ℝ)*p n < (a:ℝ)*j n := by
    rw [← he]
    linarith [mul_lt_mul_of_pos_left hh (Nat.cast_pos.mpr hb)]
  exact_mod_cast h'

theorem Tail.noninc (h : Tail z j p Q L α) (he : α*b = a)
    {N n m : ℕ} (hN : Q ≤ N) (hr : Ready z α N (3*L))
    (hn : N ≤ n) (hl : n+L ≤ m) (hu : m ≤ n+2*L) :
    gap j p a b m ≤ gap j p a b n := by
  obtain ⟨hj,_,hp⟩ := h.step hN hr hn hl hu
  have he' := Nat.le_ceil (α*(j m-j n:ℕ))
  have hs := (add_le_add_right he' (p n:ℝ)).trans hp
  rw [Nat.cast_sub hj.le] at hs
  have hm : (a:ℝ)*j m + b*p n ≤ (a:ℝ)*j n + b*p m := by
    rw [← he]
    linarith [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) b)]
  have hm' : a*j m + b*p n ≤ a*j n + b*p m := by exact_mod_cast hm
  unfold gap
  omega

/-- Both the optimizing representatives and their witnessing indices may
change at every order. Their integral deficits must nevertheless stabilize. -/
theorem Tail.exact (h : Tail z j p Q L α) :
    ∃ a b H n : ℕ, 0 < a ∧ 0 < b ∧ b < 2*L ∧ α*b=a ∧ 0 < H ∧ Q ≤ n ∧
      ∀ m ≥ n, b*p m + H = a*j m := by
  obtain ⟨a,b,ha,hb,hb',he⟩ := h.rational
  obtain ⟨N,hN,hr⟩ := h.prepare (3*L)
  have h0 : ∃ c, ∃ i ≥ N, gap j p a b i = c := ⟨_,N,le_rfl,rfl⟩
  let H := Nat.find h0
  obtain ⟨i,hi,hi'⟩ := Nat.find_spec h0
  have hH : H = gap j p a b i := hi'.symm
  have hp : 0 < H := by
    rw [hH,gap]
    exact Nat.sub_pos_of_lt (h.below_line hb he (hN.trans hi))
  have hs (m : ℕ) (hm : i+L ≤ m) : gap j p a b m ≤ gap j p a b i := by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      by_cases hu : m ≤ i+2*L
      · exact h.noninc he hN hr hi hm hu
      have hl := h.size
      have hml := ih (m-L) (by omega) (by omega)
      exact (h.noninc he hN hr (show N ≤ m-L by omega)
        (by omega : m-L+L ≤ m) (by omega)).trans hml
  refine ⟨a,b,H,i+L,ha,hb,hb',he,hp,by omega,?_⟩
  intro m hm
  have he' : gap j p a b m = H :=
    le_antisymm ((hs m hm).trans_eq hH.symm) (Nat.find_min' h0 ⟨m,by omega,rfl⟩)
  have hlt := h.below_line hb he (show Q ≤ m by omega)
  unfold gap at he'
  omega

end Reselection
end
