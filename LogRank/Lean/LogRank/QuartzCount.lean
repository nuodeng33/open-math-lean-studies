module

public import LogRank.MatchError

/-! Count discarded terms according to their final residual support. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Quartz

open Finset Match
variable {g p j m : ℕ} {I : Finset (Fin g)}

def layer (I : Finset (Fin g)) (p j : ℕ) : Finset (PairSet g) :=
  (omitted I p).filter fun x => (support I x).card = j

private def record (I : Finset (Fin g)) (x : PairSet g) : PairSet g :=
  ⟨support I x, x.2⟩

private def restore (I : Finset (Fin g)) (y : PairSet g) : PairSet g :=
  ⟨I \ (y.1 \ y.2), y.2⟩

private theorem record_inv {x : PairSet g} (hx : x ∈ layer I p j) :
    restore I (record I x) = x := by
  obtain ⟨S,U⟩ := x
  obtain ⟨hs,hu⟩ := mem_sigma.mp (mem_filter.mp hx).1
  have hi : S ⊆ I := (missed_mem.mp hs).1
  have hs' : U ⊆ S := mem_powerset.mp hu
  have h : I \ ((U ∪ (I \ S)) \ U) = S := by
    ext i
    have h₁ := @hi i
    have h₂ := @hs' i
    simp only [mem_sdiff,mem_union]
    tauto
  exact congrArg (fun A => (⟨A,U⟩ : PairSet g)) h

theorem layer_count (I : Finset (Fin g)) (p j : ℕ) :
    (layer I p j).card ≤ I.card.choose j * 2^j := by
  calc
    _ ≤ ((I.powersetCard j).sigma fun J => J.powerset).card := by
      apply card_le_card_of_injOn (record I)
      · intro x hx
        obtain ⟨h₀,h₁⟩ := mem_filter.mp hx
        obtain ⟨hs,hu⟩ := mem_sigma.mp h₀
        have hi : x.1 ⊆ I := (missed_mem.mp hs).1
        have hs' : x.2 ⊆ x.1 := mem_powerset.mp hu
        exact mem_sigma.mpr ⟨mem_powersetCard.mpr
          ⟨union_subset (hs'.trans hi) sdiff_subset,h₁⟩,
          mem_powerset.mpr subset_union_left⟩
      intro x hx y hy hh
      exact (record_inv hx).symm.trans ((congrArg (restore I) hh).trans (record_inv hy))
    _ = _ := by
      rw [card_sigma]
      trans ∑ _J ∈ I.powersetCard j, 2^j
      · exact sum_congr rfl fun J hJ => by rw [card_powerset,(mem_powersetCard.mp hJ).2]
      rw [sum_const,smul_eq_mul,card_powersetCard]

theorem ratio (hg : 128*m ≤ g) (j : ℕ) :
    128^j * m.choose j ≤ g.choose j := by
  induction j with
  | zero => simp
  | succ j ih =>
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos j)
    rw [Nat.mul_assoc,Nat.choose_succ_right_eq,Nat.choose_succ_right_eq]
    calc
      _ = (128^j * m.choose j) * (128*(m-j)) := by rw [pow_succ]; ring
      _ ≤ _ := Nat.mul_le_mul ih (by omega)

end LogRank.Quartz
