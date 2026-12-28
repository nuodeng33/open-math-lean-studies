module

public import ReverseBounds.Obstruction
public import TaperedConstruction.Main

@[expose] public section

namespace MultiplicationBudget.ReverseBounds
open Polynomial
noncomputable section

open BudgetAsymptotics.Circuit

open Filter SecondTerm AlgebraicBoundary

/-- Exact-degree density when every raw product must have degree at most
that same degree, including auxiliary products. -/
def CappedDense (m r : ℕ) : Prop :=
  ∀ v : Fin (r+1) → ℝ, v (Fin.last r) ≠ 0 → v ∈ closure (attainable r m r)

def CappedFree (m r : ℕ) : Prop :=
  ∀ q : MvPolynomial (Fin (r+1)) ℚ,
    (∀ v ∈ attainable r m r, MvPolynomial.aeval v q = 0) → q = 0

def cappedD (m : ℕ) := sSup {r | CappedFree m r}
def cappedReal (m : ℕ) := sSup {r | CappedDense m r}
def cappedAll (m : ℕ) := sSup {r | Through m r}

variable {m r b : ℕ}

theorem attainable_subset : attainable b m r ⊆ exactOutputs m r := by
  rintro _ ⟨lead,p,n,hn,run,hd,he⟩
  exact ⟨lead,p,n,hn,run.computes,hd,he⟩

theorem CappedDense.dense (h : CappedDense m r) : DenseAt m r :=
  fun v hv => closure_mono attainable_subset (h v hv)

theorem CappedFree.free (h : CappedFree m r) : NoIdentity m r :=
  fun q vanish => h q (fun v hv => vanish v (attainable_subset hv))

theorem CappedDense.free (h : CappedDense m r) : CappedFree m r := by
  intro q vanish
  let p := MvPolynomial.map (algebraMap ℚ ℝ) q
  have sub : attainable r m r ⊆ {v | MvPolynomial.eval v p = 0} := by
    intro v hv
    change MvPolynomial.eval v (MvPolynomial.map (algebraMap ℚ ℝ) q) = 0
    rw [MvPolynomial.eval_map]
    exact vanish v hv
  have closed := isClosed_eq (MvPolynomial.continuous_eval p) (continuous_const (y := (0:ℝ)))
  apply of_dense (m := m) h.dense q
  intro v hv
  have hh := closure_minimal sub closed (h v hv.1)
  change MvPolynomial.eval v (MvPolynomial.map _ q) = 0 at hh
  rw [MvPolynomial.eval_map] at hh
  exact hh

theorem full_output (h : Through m r) : CappedDense m r := by
  intro v hv
  obtain ⟨_,p,n,hn,_,e,eq⟩ := h.exact le_rfl v hv
  obtain ⟨k,hk,hp⟩ := h p e.le
  exact subset_closure ⟨hv,p,k,hk,hp,e,eq⟩

lemma through_zero (m : ℕ) : Through m 0 := by
  intro p hp
  refine ⟨0,Nat.zero_le _,.finish ?_⟩
  have hx : (1:ℝ[X]) ∈ inputs ℝ := Submodule.subset_span (by simp)
  have eq : p = C (p.coeff 0) := by
    ext i
    rcases Nat.eq_zero_or_pos i with rfl|pos
    · simp
    rw [coeff_eq_zero_of_natDegree_lt (hp.trans_lt pos),coeff_C,ite_eq_right pos.ne']
  simpa only [smul_eq_C_mul,mul_one,←eq] using (inputs ℝ).smul_mem (p.coeff 0) hx

theorem cappedD_greatest (m : ℕ) : IsGreatest {r | CappedFree m r} (cappedD m) := by
  have hb : BddAbove {r | CappedFree m r} :=
    ⟨D m,fun _ h => (D_greatest m).2 (CappedFree.free h)⟩
  exact ⟨Nat.sSup_mem ⟨0,(full_output (through_zero m)).free⟩ hb,fun _ h => le_csSup hb h⟩

theorem cappedReal_greatest (m : ℕ) : IsGreatest {r | CappedDense m r} (cappedReal m) := by
  have hb : BddAbove {r | CappedDense m r} :=
    ⟨d m,fun _ h => (d_greatest m).2 (CappedDense.dense h)⟩
  exact ⟨Nat.sSup_mem ⟨0,full_output (through_zero m)⟩ hb,fun _ h => le_csSup hb h⟩

theorem cappedAll_greatest (m : ℕ) : IsGreatest {r | Through m r} (cappedAll m) := by
  have hb : BddAbove {r | Through m r} :=
    ⟨d m,fun _ h => (d_greatest m).2 (full_output h).dense⟩
  exact ⟨Nat.sSup_mem ⟨0,through_zero m⟩ hb,fun _ h => le_csSup hb h⟩

theorem capped_order (m : ℕ) :
    cappedAll m ≤ cappedReal m ∧ cappedReal m ≤ cappedD m ∧
      cappedReal m ≤ d m ∧ cappedD m ≤ D m := by
  have h : CappedDense m (cappedReal m) := (cappedReal_greatest m).1
  have g : CappedFree m (cappedD m) := (cappedD_greatest m).1
  exact ⟨(cappedReal_greatest m).2 (full_output (cappedAll_greatest m).1),
    (cappedD_greatest m).2 h.free,(d_greatest m).2 h.dense,(D_greatest m).2 g.free⟩

end
end MultiplicationBudget.ReverseBounds
