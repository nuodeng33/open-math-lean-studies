import KSFinalSfClassify

namespace KSFinal
noncomputable section
namespace Surface
open CellCost Dyadic.Fermat Dyadic.Fermat.Letter

variable {a : ℕ}

variable {S T : Word} {t : Value a}

theorem signal_add (a : ℕ) (S T : Word) :
    signal a (S+T)=signal a S+signal a T := by
  funext k
  exact map_add (flux k) S T

theorem signal_zero (a : ℕ) : signal a 0=0 := by
  funext k
  exact map_zero (flux k)

theorem signal_pair (a : ℕ) (x : Letter) : signal a (pair x)=0 := by
  funext k
  exact free_charge k x

theorem Test.two (ht : Test t) {i j : Key a} (h : Up i j ∨ Up j i) : |t i+t j|≤1 := by
  rcases h with h|h
  · exact ht.2 i j h
  rw [add_comm]
  exact ht.2 j i h

theorem Test.quartet (ht : Test t) (hl : ∀ x∈S, live a x) (h : Makes a S)
    (hn : S.card=4) : |score t (signal a S)|≤1 := by
  rw [score_signal]
  by_cases hx : ∃ i : Key a, flux i S≠0
  · obtain ⟨i,hi⟩ := hx
    by_cases hy : ∃ j : Key a, i≠j ∧ flux j S≠0
    · obtain ⟨j,hne,hj⟩ := hy
      obtain ⟨hp,he,hi1,hz⟩ := quartet_support hl h hn hne hi hj
      have hh : ∑ k, t k * flux k S=t i * flux i S+t j * flux j S := by
        rw [← Finset.sum_subset (Finset.subset_univ ({i,j}:Finset (Key a)))]
        · simp [hne]
        intro k _ hk
        simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hk
        rw [hz k hk.1 hk.2,mul_zero]
      rw [hh,← he,← add_mul,abs_mul,hi1,mul_one]
      exact ht.two hp
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (ht.1 i)).trans ((four_bound hl h hn).2 i)
    intro j _ hji
    rw [show flux j S=0 from Classical.byContradiction fun hh => hy ⟨j,hji.symm,hh⟩,mul_zero]
  have hz (k : Key a) : flux k S=0 := Classical.byContradiction fun h0 => hx ⟨k,h0⟩
  simp [hz]

end Surface
end
end KSFinal
