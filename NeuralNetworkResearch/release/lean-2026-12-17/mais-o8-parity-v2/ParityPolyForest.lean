import ParityPolyCells

/-! Iterate transfer by backward recursion; no enumeration of words.
Total mass telescopes exactly even for points on discarded boundaries. -/
noncomputable section
namespace MAIS.CoinLine.Parity.PolySize
open MeasureTheory Set Filter Finset Metric Real
open scoped ENNReal Classical Topology

variable {ι : Type} [Fintype ι] {S : System ι} {H : Bounds S}

variable (P : Piece H) {A : Set Point}

theorem charge_back (ha : IsClosed A) :
    charge P (back S A) = ∑ i, charge (step P i) A := by
  let f := fun i => (selected S i A).indicator P.f
  have hi (i : ι) (_ : i ∈ Finset.univ) :
      Integrable (f i) (volume.restrict P.face) :=
    Integrable.indicator (total_integrable P) (selected_closed S i ha).measurableSet
  have he : (back S A).indicator P.f =ᵐ[volume.restrict P.face] fun x => ∑ i, f i x := by
    filter_upwards [ae_restrict_of_ae S.unique] with x hu
    by_cases hx : x ∈ back S A
    · obtain ⟨i,hix⟩ := mem_iUnion.mp hx
      change x ∈ selected S i A at hix
      rw [Set.indicator_of_mem hx,Finset.sum_eq_single_of_mem i (mem_univ i)]
      · exact (Set.indicator_of_mem hix P.f).symm
      · intro j _ hji
        exact Set.indicator_of_notMem (fun hj : x ∈ selected S j A =>
          hji (hu j i hj.1 hix.1)) P.f
    · rw [Set.indicator_of_notMem hx]
      exact (sum_eq_zero fun i _ => Set.indicator_of_notMem
        (fun hi : x ∈ selected S i A => hx (mem_iUnion.mpr ⟨i,hi⟩)) P.f).symm
  have hu := integral_congr_ae he
  rw [integral_finset_sum _ hi,integral_indicator (back_closed S ha).measurableSet,
    Measure.restrict_restrict (back_closed S ha).measurableSet,Set.inter_comm] at hu
  refine hu.trans (sum_congr rfl fun i _ => ?_)
  unfold f
  rw [integral_indicator (selected_closed S i ha).measurableSet,
    Measure.restrict_restrict (selected_closed S i ha).measurableSet,Set.inter_comm]
  exact change_piece P i ha

def forest : ℕ → Piece H → ℝ
  | 0, p => cost p
  | n+1, p => ∑ i, forest n (step p i)

theorem forest_block (n : ℕ) (Q : Piece H) :
    forest (n+1) Q ≤ (1/2)*forest n Q + loss H * charge Q (finite S n) := by
  induction n generalizing Q with
  | zero =>
    have hc : charge Q (finite S 0) = total Q := by
      unfold charge finite
      rw [inter_eq_self_of_subset_left Q.inside]
      rfl
    rw [hc]
    exact cost_block Q
  | succ n ih =>
    rw [forest,forest,finite,charge_back Q (finite_compact S n).isClosed]
    have h := sum_le_sum (s:=Finset.univ) (fun i _ => ih (step Q i))
    rwa [sum_add_distrib,←mul_sum,←mul_sum] at h

theorem forest_bound (n m : ℕ) (Q : Piece H) :
    charge Q (finite S (m+n)) ≤ forest n Q * √(area S m) := by
  induction n generalizing Q with
  | zero => exact charge_cap Q (finite_compact S m)
  | succ n ih =>
    rw [Nat.add_succ,finite,charge_back Q (finite_compact S (m+n)).isClosed,forest,sum_mul]
    exact sum_le_sum fun i _ => ih (step Q i)

theorem start_charge (H : Bounds S) (n : ℕ) : charge (start H) (finite S n) = area S n := by
  change (∫ _ in S.box ∩ finite S n, (1:ℝ)) = _
  rw [inter_eq_self_of_subset_right (finite_sub S n),setIntegral_const,smul_eq_mul,mul_one]
  rfl

theorem recurrence (H : Bounds S) (n : ℕ) :
    forest (n+1) (start H) ≤ (1/2)*forest n (start H) + loss H * area S n := by
  simpa only [start_charge] using forest_block n (start H)

theorem concentration (H : Bounds S) (n m : ℕ) :
    area S (m+n) ≤ forest n (start H) * √(area S m) := by
  simpa only [start_charge] using forest_bound n m (start H)

end MAIS.CoinLine.Parity.PolySize
