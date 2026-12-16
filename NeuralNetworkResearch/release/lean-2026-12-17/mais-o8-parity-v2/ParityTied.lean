import ParityDown
namespace MAIS.CoinLine.Parity
open Mixed Finset Filter
open scoped Topology

/-- §5, including all top, no-top and negative-price possibilities.
    It suffices to have *one* training tie. No ray enumeration. -/
theorem endpoint_probe_ne {U : Hidden} (h : balanced U)
    (ht : ∃ i : Site, g U i = 0) (hl : ∃ i : Site, 0 < g U i) :
    gate U (probe L) ≠ 0 := by
  intro hx
  obtain ⟨i,hi⟩ := hl
  rcases lt_trichotomy U.2.1 0 with hp|hp|hp
  · have he := hx
    simp only [input.2.2.2.2,gate,mul_zero,add_zero] at he
    have hc : U.2.2 < U.2.1 := by
      by_contra! hh
      exact mirror_balance_obstruction hh (by linarith) h
    have hn : (negatives U).Nonempty := by
      by_contra hd
      exact hi.not_ge (balanced_no_negative h hd i)
    exact DownCheck.blocked hp hc hx ht h hn
  · obtain ⟨j,hj⟩ := ht
    simp only [input.2.2.2.2,gate,mul_zero,add_zero,hp,zero_mul] at hx
    simp only [g,gate,x,hx,hp,zero_mul,zero_add] at hi hj
    have hc : (0:ℝ) < c j := by exact_mod_cast (encoded j).2.1
    have h0 := (mul_eq_zero.mp hj).resolve_right hc.ne'
    rw [h0,zero_mul] at hi
    exact (lt_irrefl 0) hi
  · exact hi.not_ge (positive_price_tied_endpoint hp hx ht h i)

/-- The mask changes at arbitrarily large times if and only if at least
    one switch recurs (only the forward implication is needed here). -/
theorem recurrent_tie {Y : ℕ → State} {U : Hidden}
    (hu : Tendsto (fun n => u (Y n)) atTop (𝓝 U))
    (h : ¬ ∃ M, ∀ᶠ n in atTop, live L (u (Y n)) = M) :
    ∃ i : Site, g U i = 0 := by
  by_contra! ht
  apply h
  refine ⟨live L U,?_⟩
  have h' : ∀ᶠ n in atTop, ∀ i : Site, 0 < g (u (Y n)) i ↔ 0 < g U i := by
    apply eventually_all.mpr
    intro i
    rcases lt_or_gt_of_ne (ht i) with hi|hi
    · exact ((g_limit hu i).eventually (gt_mem_nhds hi)).mono fun n h' =>
        iff_of_false h'.not_gt hi.not_gt
    · exact ((g_limit hu i).eventually (lt_mem_nhds hi)).mono fun n h' =>
        iff_of_true h' hi
  filter_upwards [h'] with n hn
  ext i
  rw [mem_live,mem_live,hn i]

end MAIS.CoinLine.Parity
