import TurnWindow

open Finset
open scoped Classical
noncomputable section
namespace SpectralMenu

open PowerSeries Block

variable {r m g n b N j : ℕ}

/-- The minimum among all realisable costs at q = n + (m+1). -/
theorem floor_bound (hr : 2 ≤ r) (hm : r ≤ m) (hn : r ≤ n+1)
    (x : Profile r) {c : ℕ} (hf : Fits m x (n+(m+1)) c) : n+2-r ≤ c := by
  obtain ⟨j,hj,h⟩ := last_signal (by omega) x (n+1-r)
  by_contra! h'
  exact h (compulsory x (by omega) hf _ (by omega) (by omega))

theorem floor_attained (hr : 2 ≤ r) (hm : r ≤ m) (hn : r ≤ n+1) :
    ∃ x : Profile r, Fits m x (n+(m+1)) (n+2-r) := by
  obtain ⟨x,hx⟩ := fit_zeros (r := r) (Ico (n+2-r) (n+1)) (by rw [Nat.card_Ico];omega)
  refine ⟨x,sufficient x (by omega) (by omega) ?_⟩
  exact fun i hi hi' => (hx i).mpr (mem_Ico.mpr ⟨hi',Nat.lt_succ_of_le hi⟩)

theorem first_live (hr : 2 ≤ r) (hm : r ≤ m) (hn : r ≤ n+1)
    (x : Profile r) (hf : Fits m x (n+(m+1)) (n+2-r)) :
    signal x (n+1-r) ≠ 0 := by
  obtain ⟨j,hj,h⟩ := last_signal (by omega) x (n+1-r)
  by_cases hz : j = 0
  · simpa [hz] using h
  exact (h (compulsory x (by omega) hf _ (by omega) (by omega))).elim

/-- Equality at the optimum singles out the entire profile.
Only r-1 terminal zeros and the fixed first entry are used. -/
theorem floor_unique (hr : 2 ≤ r) (hm : r ≤ m) (hn : r ≤ n+1)
    {x y : Profile r} (hx : Fits m x (n+(m+1)) (n+2-r))
    (hy : Fits m y (n+(m+1)) (n+2-r)) : x = y := by
  let k := n+1-r
  have h : ∀ j < r, ∑ i, (signal y k*x.val i - signal x k*y.val i)*(freq i)^(k+j) = 0 := by
    intro j hj
    simp_rw [sub_mul,sum_sub_distrib,mul_assoc,← Finset.mul_sum]
    change signal y k * signal x (k+j) - signal x k * signal y (k+j) = 0
    rcases j.eq_zero_or_pos with h|h
    · simp [h,mul_comm]
    have hz := compulsory x (by omega) hx (k+j) (by unfold k;omega) (by unfold k;omega)
    have ht := compulsory y (by omega) hy (k+j) (by unfold k;omega) (by unfold k;omega)
    rw [hz,ht,mul_zero,mul_zero,sub_self]
  have he := cancel (fun i => signal y k*x.val i - signal x k*y.val i) k h
  let z : Fin r := ⟨0,by omega⟩
  have he' := sub_eq_zero.mp (he z)
  rw [x.property z rfl,y.property z rfl,mul_one,mul_one] at he'
  have hl : signal x k ≠ 0 := first_live hr hm hn x hx
  apply Subtype.ext
  funext i
  have hu := sub_eq_zero.mp (he i)
  rw [he'] at hu
  exact mul_left_cancel₀ hl hu

theorem eventually_full (hr : 2 ≤ r) (hm : r ≤ m) (T : Finset (Profile r)) :
    ∃ n₀, ∀ n ≥ n₀, ∀ x ∈ T,
      Fits m x (n+(m+1)) (n+1) ∧ ∀ c, Fits m x (n+(m+1)) c → n+1 ≤ c := by
  obtain ⟨n₀,h₀⟩ := finite_fails (by omega) T
  refine ⟨n₀,fun n hn x hx => ⟨baseline x (by omega) n,?_⟩⟩
  intro c hc
  by_contra! he
  exact h₀ n hn x hx (compulsory x (by omega) hc n le_rfl (by omega))

end SpectralMenu
end
