import MatchGateRank

namespace MatchGate
universe u
variable {ι : Type*} {K : Type u} [Field K] [CharZero K]
    {E : Type*} [AddCommGroup E] [Module K E] [DecidableEq ι]

theorem all_pairs {m : ℕ} {s : Finset ι} {v : ι → E →ₗ[K] K}
    (hc : s.card = 2 * (m+2))
    (h : ∀ i ∈ s, ∀ j ∈ s.erase i, PairRow s v i j) :
    ∃ x, Gate s (fun a => v a x) := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
  obtain ⟨j,hj⟩ := Finset.card_pos.mp
    (show 0 < (s.erase i).card by rw [Finset.card_erase_of_mem hi]; omega)
  obtain ⟨k,hk⟩ := Finset.card_pos.mp
    (show 0 < ((s.erase i).erase j).card by
      rw [Finset.card_erase_of_mem hj, Finset.card_erase_of_mem hi]; omega)
  obtain ⟨x,hx⟩ := h i hi j hj
  obtain ⟨y,hy⟩ := h i hi k (Finset.mem_of_mem_erase hk)
  obtain ⟨z,hz⟩ := h j (Finset.mem_of_mem_erase hj) k
    (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hk).1,
      Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hk)⟩)
  refine ⟨x+y-z,spike (m:=m+1) hi hj hc ?_⟩
  intro a ha
  rw [map_sub,map_add,hx a ha,hy a ha,hz a ha]
  by_cases h' : a = i <;> simp only [h',ite_true,ite_false] <;> ring

/-- Rank at least half the number of positions plus one gives two odd groups.
The evaluations are allowed to repeat or vanish. -/
theorem extract [FiniteDimensional K E] (m : ℕ) (s : Finset ι) (v : ι → E →ₗ[K] K)
    (hv : Detects s v) (hc : s.card = 2*(m+1))
    (hd : m+2 ≤ Module.finrank K E) :
    ∃ x, Gate s (fun a => v a x) := by
  induction m generalizing E s with
  | zero => exact detects_two hv hc hd
  | succ m ih =>
    by_cases h : ∀ i ∈ s, ∀ j ∈ s.erase i, PairRow s v i j
    · exact all_pairs hc h
    push Not at h
    obtain ⟨i,hi,j,hj,h⟩ := h
    have hjn := (Finset.mem_erase.mp hj).1
    have hK := ker_bound (v i-v j)
    have hc' : ((s.erase i).erase j).card = 2*(m+1) := by
      rw [Finset.card_erase_of_mem hj, Finset.card_erase_of_mem hi]; omega
    obtain ⟨x,hx⟩ := ih _ _ (detects_on_ker hv hjn.symm h) hc' (by omega)
    exact ⟨x.val, move hi hj (sub_eq_zero.mp x.property) hx⟩

end MatchGate
