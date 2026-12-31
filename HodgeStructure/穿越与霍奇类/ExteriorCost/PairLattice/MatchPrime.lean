import MatchBase
import Mathlib.Algebra.Field.ZMod

noncomputable section

namespace PairLattice

variable {ι F V : Type*} [Fintype ι] [LinearOrder ι] [Field F]
    {h : V → F} {b : V → V → F}

theorem independent (tests : ∀ p : Match ι, ∃ x, Test h b x p)
    (s : Finset (Match ι)) (f : Match ι → F)
    (zero : ∀ x : ι → V, ∑ p ∈ s, f p * readout h b x p = 0) :
    ∀ p ∈ s, f p=0 := by
  classical
  intro p hp
  by_contra! hn
  let a := s.filter (fun q => f q ≠ 0)
  have ha : a.Nonempty := ⟨p,Finset.mem_filter.mpr ⟨hp,hn⟩⟩
  obtain ⟨q,hq,hmax⟩ := Finset.exists_max_image a (fun q => (moved q).card) ha
  obtain ⟨hqs,hqf⟩ := Finset.mem_filter.mp hq
  obtain ⟨x,t⟩ := tests q
  have hz := zero x
  rw [Finset.sum_eq_single_of_mem q hqs] at hz
  · exact (mul_ne_zero hqf (self t)) hz
  · intro j hj hjq
    by_cases hjf : f j = 0
    · rw [hjf,zero_mul]
    · have ht : readout h b x j = 0 := by
        by_contra! he
        exact hjq (detect t he (hmax j (Finset.mem_filter.mpr ⟨hj,hjf⟩))).symm
      rw [ht,mul_zero]

theorem prime {p : ℕ} [Fact p.Prime] {u : V → ZMod p} {v : V → V → ZMod p}
    (tests : ∀ q : Match ι, ∃ x, Test u v x q)
    (s : Finset (Match ι)) (f : Match ι → ℤ)
    (zero : ∀ x : ι → V, ∑ q ∈ s, (f q : ZMod p) * readout u v x q = 0) :
    ∀ q ∈ s, (p : ℤ) ∣ f q := by
  intro q hq
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    (independent tests s (fun j => (f j : ZMod p)) zero q hq)

end PairLattice
