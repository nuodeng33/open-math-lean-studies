module
public import RollingFourier.ActualGate

@[expose] public section
namespace MultiplicationBudget.RollingFourier
open Finset CutRanks Variations Specialization ProjectiveSections LocalFlags
noncomputable section
variable {K : Type} [Field K] [CharZero K]

abbrev Reach (P : Route K) (i : ℕ) := {D : Finset ℕ // State P i D}

def replayStep {P : Route K} {n bound i : ℕ} (valid : P.Valid bound n) (hi : i<n)
    (s : Reach P i) (action : Option (ℕ×ℕ)) : Reach P (i+1) :=
  let g := choose_gate_plan valid hi s.property
  match action with
  | none => ⟨insert g.z s.val,g.select.ordinary⟩
  | some xy =>
    let H := gate_plan_step g true xy.1 xy.2
    ⟨Classical.choose H,(Classical.choose_spec H).2.1⟩

lemma replayStep_mono {P : Route K} {n bound i : ℕ} (valid : P.Valid bound n) (hi : i<n)
    (s : Reach P i) (action : Option (ℕ×ℕ)) : s.val ⊆ (replayStep valid hi s action).val := by
  cases action with
  | none => exact subset_insert _ _
  | some xy => exact (Classical.choose_spec (gate_plan_step (choose_gate_plan valid hi s.property) true xy.1 xy.2)).1

lemma replayStep_none {P : Route K} {n bound i : ℕ} (valid : P.Valid bound n) (hi : i<n)
    (s : Reach P i) : (replayStep valid hi s none).val = insert (choose_gate_plan valid hi s.property).z s.val := rfl

lemma replayStep_accepted {P : Route K} {n bound i : ℕ} (valid : P.Valid bound n) (hi : i<n)
    (s : Reach P i) (x y : ℕ)
    (hx : x ∈ (choose_gate_plan valid hi s.property).F)
    (hy : y ∈ (choose_gate_plan valid hi s.property).G x) :
    x+y ∈ (replayStep valid hi s (some (x,y))).val := by
  exact (Classical.choose_spec (gate_plan_step (choose_gate_plan valid hi s.property) true x y)).2.2.1 ⟨rfl,hx,hy⟩

def replayPrefix {P : Route K} {n bound p : ℕ} (valid : P.Valid bound n)
    (s : Reach P p) (act : ℕ → Option (ℕ×ℕ)) : (i : ℕ) → p+i ≤ n → Reach P (p+i)
  | 0,_ => s
  | i+1,hi => replayStep valid (by omega : p+i<n)
        (replayPrefix valid s act i (by omega)) (act i)

lemma replayPrefix_mono {P : Route K} {n bound p : ℕ} (valid : P.Valid bound n)
    (s : Reach P p) (act : ℕ → Option (ℕ×ℕ)) (i : ℕ) (hi : p+(i+1)≤n) :
    (replayPrefix valid s act i (by omega)).val ⊆ (replayPrefix valid s act (i+1) hi).val := by
  exact replayStep_mono valid (by omega) _ _

lemma replayPrefix_depends {P : Route K} {n bound p : ℕ} (valid : P.Valid bound n)
    (s : Reach P p) (act act' : ℕ → Option (ℕ×ℕ)) (i : ℕ) (hi : p+i≤n)
    (h : ∀ j < i, act j = act' j) : replayPrefix valid s act i hi = replayPrefix valid s act' i hi := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [replayPrefix]
    rw [ih (by omega) (fun j hj => h j (by omega)),h i (by omega)]
lemma replayPrefix_persists {P : Route K} {n bound p : ℕ} (valid : P.Valid bound n)
    (s : Reach P p) (act : ℕ → Option (ℕ×ℕ)) (i j : ℕ) (hij : i≤j) (hj : p+j≤n) :
    (replayPrefix valid s act i (by omega)).val ⊆ (replayPrefix valid s act j hj).val := by
  induction j with
  | zero =>
      have H : i = 0 := by omega
      subst i
      exact Subset.rfl
  | succ j ih =>
    by_cases H : i=j+1
    · subst i; exact Subset.rfl
    · exact (ih (by omega) (by omega)).trans (replayPrefix_mono valid s act j hj)

lemma replay_accepted_persists {P : Route K} {n bound p : ℕ} (valid : P.Valid bound n)
    (s : Reach P p) (act : ℕ → Option (ℕ×ℕ)) (i j x y : ℕ) (hij : i<j) (hj : p+j≤n)
    (ha : act i=some (x,y))
    (hx : x∈(choose_gate_plan valid (by omega : p+i<n) (replayPrefix valid s act i (by omega)).property).F)
    (hy : y∈(choose_gate_plan valid (by omega : p+i<n) (replayPrefix valid s act i (by omega)).property).G x) :
    x+y∈(replayPrefix valid s act j hj).val := by
  have H : x+y∈(replayPrefix valid s act (i+1) (by omega)).val := by
    simp only [replayPrefix,ha]
    exact replayStep_accepted valid (show p + i < n by omega) _ x y hx hy
  exact replayPrefix_persists valid s act (i+1) j (by omega) hj H

end
end MultiplicationBudget.RollingFourier
