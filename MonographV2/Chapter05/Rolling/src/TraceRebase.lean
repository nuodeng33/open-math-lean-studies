module
public import RollingFourier.RollingRows
@[expose] public section
namespace MultiplicationBudget.RollingFourier
open Finset
noncomputable section

/-- Future source choices do not change an already constructed tagged
trace. The exact retained law and every original price row stay fixed. -/
theorem preparationTrace_rebase {G H:ℕ→Finset ℕ} {d:ℕ→ℕ} {k:ℕ} {p:Law}
    (pt:PreparationTrace (originalMixtures G) d k p)
    (heq : ∀ i : ℕ, 1 ≤ i → i ≤ k → G i = H i) :
    ∃ qt:PreparationTrace (originalMixtures H) d k p,
      ∀ h,qt.taggedRows h=pt.taggedRows h := by
  classical
  induction pt with
  | @first p cur =>
    have e : originalMixtures G 1=originalMixtures H 1 := by
      unfold originalMixtures
      rw [heq 1 le_rfl le_rfl]
    let cur' : SumTrace (originalMixtures H 1) (d 1) p := e ▸ cur
    have hcast : ∀ h,cur'.taggedRows h=cur.taggedRows h := by
      have gen : ∀ {a b:Law} (ee:a=b) (u:SumTrace a (d 1) p) h,
          (ee ▸ u : SumTrace b (d 1) p).taggedRows h=u.taggedRows h := by
        intro a b ee u h; subst b; rfl
      exact fun h=>gen e cur h
    exact ⟨.first cur',fun h=>by simp only [PreparationTrace.taggedRows,hcast]⟩
  | @next i old cur prev now merge ih =>
    obtain ⟨prev',hprev⟩ := ih (fun j hj hji=>heq j hj (by omega))
    have e : originalMixtures G (i+1)=originalMixtures H (i+1) := by
      unfold originalMixtures
      rw [heq 1 le_rfl (by omega),heq (i+1) (by omega) le_rfl]
    let now' : SumTrace (originalMixtures H (i+1)) (d (i+1)) cur := e ▸ now
    have hcast : ∀ h,now'.taggedRows h=now.taggedRows h := by
      have gen : ∀ {a b:Law} (ee:a=b) (u:SumTrace a (d (i+1)) cur) h,
          (ee ▸ u : SumTrace b (d (i+1)) cur).taggedRows h=u.taggedRows h := by
        intro a b ee u h; subst b; rfl
      exact fun h=>gen e now h
    exact ⟨.next prev' now' merge,fun h=>by simp only [PreparationTrace.taggedRows,hcast,hprev]⟩
#print axioms preparationTrace_rebase
end
end MultiplicationBudget.RollingFourier
