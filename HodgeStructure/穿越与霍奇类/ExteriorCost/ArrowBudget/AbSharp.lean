import AbFermat

namespace ArrowBudget

def terms (d : ℤ) (L : Table) :=
  mass L (tag up) + 2*d = mass L (tag down) ∧
  2 ∣ twos d + pairs d ∧
  twos d + mass L (tag up) + mass L (tag down) = critical d ∧
  4 ∣ (2*twos d + mass L (tag up) + 3*mass L (tag down))

theorem ledger {d : ℤ} {L : Table} (F : Fits (side d) (other d) (hodge d) L)
    (H : quarters L) (h : (L.length:ℤ) = rank d + skip d) : terms d L := by
  obtain ⟨g,n⟩ := rigidity F H h
  exact ⟨by omega,⟨_,half_zero d⟩,root_count g,⟨_,weighted_count g⟩⟩

theorem sextic_spectrum (n : ℕ) :
    (∃ L : Table, Fits 22 32 8 L ∧ L.length = n) ↔
      ∃ k : ℕ, n = 56 + 2*k := by
  have H := allowed (d := 3) (by decide) n
  norm_num [side,other,rank,skip,hodge] at H
  exact H.trans (exists_congr fun k => by omega)

theorem sextic {L : Table} (H : Fits 22 32 8 L) (q : quarters L) (n : L.length = 56) :
    mass L (tag up) = 24 ∧ mass L (tag down) = 30 ∧ mass L (tag cross) = 2 ∧ terms 3 L := by
  obtain ⟨a,b,c⟩ := equality H (by omega) q
  exact ⟨by omega,by omega,by omega,ledger H q (by rw [n]; decide)⟩

end ArrowBudget
