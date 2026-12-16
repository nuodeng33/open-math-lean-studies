import ParityHistLoss
/-! If there was no exceptional guard at or after J, the ideal
suffix costs only the area of an ordinary (n−J)-step survivor, up to
a constant depending on J, not on n. -/
noncomputable section
namespace MAIS.CoinLine.Parity.History
open Set Metric Finset
variable {ι : Type} {D : Dynamics ι} {n : ℕ} {r s : ℝ} {y : Plane}
  {w : Fin n → ι} {z : ListOf n}

open MeasureTheory
open scoped ENNReal Classical
variable {C ξ : ℝ} {P : Guard ι} {T : Set ℝ} {J : ℕ}

def drop (w : Fin n → ι) (J : ℕ) : Fin (n-J) → ι :=
  fun i => w ⟨J+i.val,by omega⟩

theorem run_drop (L : Local D) {v : Base} (h : v ∈ clean D w 0) (hj : J ≤ n)
    (i : Fin (n-J+1)) :
    run D (drop w J) 0 (run D w 0 v ⟨J,by omega⟩).2 i =
      run D w 0 v ⟨J+i.val,by omega⟩ := by
  induction i using Fin.induction with
  | zero =>
    have hz := (path_zero L h.2 (clean_path h) ⟨J,by omega⟩).1
    rw [run_zero]; exact Prod.ext hz.symm rfl
  | succ i hi =>
    rw [run_succ,hi]
    exact (run_succ D w 0 v ⟨J+i.val,by omega⟩).symm

def survive (D : Dynamics ι) (P : Guard ι) (T : Set ℝ) (n : ℕ) : Set Base :=
  {v | v.1 ∈ T ∧ ∃ w : Fin n → ι, (∀ i, run D w 0 v i ∈ slab D) ∧ keep D P w 0 v 0}

theorem into_survive (L : Local D) {v : Base} (h : v ∈ clean D w 0) (hj : J ≤ n)
    (ht : v.1 ∈ T) (ha : keep D P w 0 v J) :
    (run D w 0 v ⟨J,by omega⟩).2 ∈ survive D P T (n-J) := by
  refine ⟨(zero_long L h _).symm ▸ ht,drop w J,?_,?_⟩
  · intro i
    rw [run_drop L h hj]
    exact h.1 _
  · intro i _
    rw [run_drop L h hj]
    exact ha ⟨J+i.val,by omega⟩ (by simp)

theorem no_late_cost [Fintype ι] (L : Local D) (hk : 0 ≤ D.k)
    (c : InverseControl D C ξ) (G : Cone D) (hp : UniqueGuards P)
    (hj : J ≤ n) (A : Finset (Fin n → ι)) (E : (Fin n → ι) → Set Base)
    {b : ℝ} (hb : 0 ≤ b)
    (hcost : ∀ s ∈ T, ∀ a v, v ∈ slab D → v.1 = 0 → v.2.1 = s →
      |(base (G.P a v) 0).det|⁻¹ ≤ b)
    (hmeas : ∀ w ∈ A, MeasurableSet (E w))
    (he : ∀ w ∈ A, ∀ v ∈ E w, v ∈ clean D w 0 ∧ v.1 ∈ T ∧ keep D P w 0 v J) :
    ∑ w ∈ A, volume (E w) ≤ Fintype.card (Fin J → ι) *
      (ENNReal.ofReal (b^J) * volume (survive D P T (n-J))) := by
  refine suffix_group L hk c G hp le_rfl hj Finset.univ A E _ hb
    (fun _ h => hcost _ h.1) (fun _ _ => Finset.mem_univ _) hmeas ?_
  intro w hw v hv
  obtain ⟨hz,ht,ha⟩ := he w hw v hv
  exact ⟨hz,ha,into_survive L hz hj ht ha⟩

end MAIS.CoinLine.Parity.History

