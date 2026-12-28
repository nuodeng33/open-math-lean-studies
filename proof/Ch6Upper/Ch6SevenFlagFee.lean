module
public import Ch6Upper.Ch6SevenFlagSieve
public import KhanBounds.TrackCore

@[expose] public section

/-! Original seven-gate flag fee: all ordinary branches and the third
doubling saving are genuinely inherited from the normalized actual gate
payment. The special paid 8×8 cancellation at pivot 12 is separate. -/
namespace MF25.SevenFlag
open Polynomial MultiplicationBudget
open BudgetAsymptotics.Circuit ReverseBounds KhanBounds

theorem missing_eq_forced (D : Finset ℕ) (a b z : ℕ) :
    missing D a b z = (forced D a b z).card := by
  unfold missing forced lower
  rw [Finset.filter_filter]
  congr 1
  ext j
  simp only [Finset.mem_filter]
  tauto

theorem high_eq_rank (D : Finset ℕ) (a : ℕ) : high D a = rank D a := rfl

theorem ordinary_fee_le (D : Finset ℕ) (n a b z : ℕ) (hd : D.card=n+2) :
    max (high D a+high D b+max (missing D a b z) (missing D b a z))
      (2*(D.card-2)-(z-(D.filter (fun d=>d<z)).card)) ≤ fee D n a b z := by
  have hcut : cutoff D a b z ≤ z := by
    unfold cutoff
    split <;> omega
  have hsubset : gaps D a b z ⊆ Finset.range z \ D := by
    intro j hj
    rw [gaps,Finset.mem_sdiff,Finset.mem_range] at hj
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (hj.1.trans_le hcut),hj.2⟩
  have hcap := Finset.card_le_card hsubset
  have he : Finset.range z ∩ D = D.filter (fun d=>d<z) := by
    ext j
    simp [and_comm]
  rw [Finset.card_sdiff,Finset.inter_comm D (Finset.range z),he,Finset.card_range] at hcap
  rw [missing_eq_forced,missing_eq_forced,high_eq_rank,high_eq_rank,hd]
  unfold fee
  apply max_le
  · exact le_max_left _ _
  · apply le_trans _ (le_max_right _ _)
    omega

theorem third_doubling_fee : 1 ≤ fee {0,1,2,4} 2 4 4 8 := by
  decide +kernel

/-- Ordinary and third doubling branches: the actual original loss is at
most the actual payment bound. The exceptional paid 8×8 cancellation
requires its own geometric payment. -/
theorem gateLoss_le_fee_except (D : Finset ℕ) (n a b z : ℕ) (hd : D.card=n+2)
    (hthird : D.card-2=2 ∧ z=8 → D={0,1,2,4} ∧ a=4 ∧ b=4)
    (hex : ¬(D={0,1,2,4,8,16} ∧ a=8 ∧ b=8 ∧ z=12)) :
    gateLoss D a b z ≤ fee D n a b z := by
  unfold gateLoss
  dsimp only
  rw [ite_eq_right hex]
  split
  · rename_i h
    refine max_le (ordinary_fee_le D n a b z hd) ?_
    have hz : z=8 := h.2
    obtain ⟨rfl,rfl,rfl⟩ := hthird h
    subst z
    have hn : n=2 := by
      have hc : ({0,1,2,4} : Finset ℕ).card=4 := by decide
      omega
    subst n
    exact third_doubling_fee
  · exact ordinary_fee_le D n a b z hd

variable {K : Type} [Field K] [CharZero K] {V : Space K}
  {s : Finset K} {D : Finset ℕ} {p : K[X]} {r : ℕ}

/-- Actual readout uses only pivots at or below output degree.
This gives the printed high-row loss, not a uniform nine-row count. -/
theorem actual_readout_low (df : Defined (generated s) V) (piv : Pivots V D)
    (hp : p∈V) (hd : p.natDegree=r)
    (hi : AlgebraicIndependent ℚ (fun j : Fin (r+1) => p.coeff j.val)) :
    r+1+high D r ≤ s.card+D.card := by
  classical
  let L := D.filter (fun j=>j≤r)
  let t := s ∪ L.image p.coeff
  have ht := df.mono (generated_mono (show s ⊆ t from Finset.subset_union_left))
  have hx : Over (generated t) p := ht.known piv hp fun j hj hle =>
    in_generated (Finset.mem_union_right _ (Finset.mem_image_of_mem p.coeff
      (Finset.mem_filter.mpr ⟨hj,hd ▸ hle⟩)))
  have hparam := param_bound hi fun i => hx i.val
  have hcard : t.card ≤ s.card+L.card :=
    (Finset.card_union_le ..).trans (Nat.add_le_add_left Finset.card_image_le _)
  have hsplit : L.card+high D r=D.card := by
    rw [high_eq_rank]
    exact rank_split D r
  omega

/-- After actual normalization and geometric savings, the seven-gate
parameter count yields exactly the printed terminal inequality. -/
theorem actual_terminal_budget {e : ℕ}
    (df : Defined (generated s) V) (piv : Pivots V D) (hp : p∈V)
    (hd : p.natDegree=r)
    (hi : AlgebraicIndependent ℚ (fun j : Fin (r+1) => p.coeff j.val))
    (hcard : D.card=9) (hpay : s.card+e≤42) :
    r+e+high D r≤50 := by
  have h := actual_readout_low df piv hp hd hi
  omega

#print axioms ordinary_fee_le
#print axioms gateLoss_le_fee_except
#print axioms actual_readout_low
#print axioms actual_terminal_budget
end MF25.SevenFlag
