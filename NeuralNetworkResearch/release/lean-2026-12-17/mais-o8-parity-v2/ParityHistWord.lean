import ParityHistPrefix
/-! No price paid for the suffix: two ideal starts with equal input,
equal prefix and unique accepted letters thereafter have identical words. -/
noncomputable section
namespace MAIS.CoinLine.Parity.History
open Set Metric Finset
variable {ι : Type} {D : Dynamics ι} {n : ℕ} {r s : ℝ} {y : Plane}
  {w : Fin n → ι} {z : ListOf n}

open MeasureTheory
open scoped ENNReal
abbrev Guard (ι : Type) := ι → Row → Prop
def UniqueGuards (P : Guard ι) := ∀ i j v, P i v → P j v → i = j

def keep (D : Dynamics ι) (P : Guard ι) (w : Fin n → ι) (r : ℝ)
    (v : Base) (m : ℕ) := ∀ i : Fin n, m ≤ i.val → P (w i) (run D w r v i.castSucc)

def cut {j : ℕ} (w : Fin n → ι) (hj : j ≤ n) : Fin j → ι :=
  fun k => w (k.castLE hj)

theorem follow {u : Fin n → ι} {v : Base} (i : Fin (n+1))
    (he : ∀ j : Fin n, j.val < i.val → w j = u j) :
    run D w r v i = run D u r v i := by
  induction i using Fin.induction with
  | zero => rfl
  | succ i hi =>
    rw [run_succ,run_succ,he i (by simp),hi (fun j h => he j (Nat.lt_succ_of_lt h))]

theorem suffix_unique {u : Fin n → ι} {v : Base} {m : ℕ}
    {P : Guard ι} (huniq : UniqueGuards P)
    (hp : ∀ i : Fin n, i.val < m → w i = u i)
    (hw : keep D P w r v m) (hu : keep D P u r v m) :
    w = u := by
  funext i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    by_cases h : i.val < m
    · exact hp i h
    have hw' := hw i (Nat.le_of_not_lt h)
    rw [follow (u := u) i.castSucc (fun j hj => ih j (show j.val < i.val from hj))] at hw'
    exact huniq _ _ _ hw' (hu i (Nat.le_of_not_lt h))

theorem cut_run {j : ℕ} (hj : j ≤ n) (w : Fin n → ι) (v : Base) (i : Fin (j+1)) :
    run D (cut w hj) r v i =
      run D w r v (i.castLE (Nat.succ_le_succ hj)) := by
  induction i using Fin.induction with
  | zero => rfl
  | succ i hi =>
    rw [run_succ,hi]
    exact (run_succ D w r v (i.castLE hj)).symm

theorem cut_term {j : ℕ} (hj : j ≤ n) (w : Fin n → ι) (v : Base) :
    term D (cut w hj) r v = (run D w r v ⟨j,Nat.lt_succ_of_le hj⟩).2 :=
  congrArg Prod.snd (cut_run hj w v (Fin.last j))

theorem cut_clean {j : ℕ} (hj : j ≤ n) {v : Base} (hv : v ∈ clean D w 0) :
    v ∈ clean D (cut w hj) 0 := by
  have h (i : Fin (j+1)) : run D (cut w hj) 0 v i ∈ slab D := by
    rw [cut_run]; exact hv.1 _
  have hg := h (Fin.last j)
  refine ⟨h,⟨⟨le_rfl,D.hR.le⟩,hg.2.2,?_⟩⟩
  simp only [zero_pow (show 2 ≠ 0 by decide),mul_zero,sub_zero,add_zero,Set.Icc_self]
  exact singleton_subset_iff.mpr hg.2.1

end MAIS.CoinLine.Parity.History

