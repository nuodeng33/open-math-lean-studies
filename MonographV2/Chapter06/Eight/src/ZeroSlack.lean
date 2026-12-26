import RestoredHistories56
import MainBudget
namespace MF25.ChapterSix.ZeroSlack
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns MF25.ChapterSix.MainBudget MF25.ChapterSix.RealHistory
/-- Two transparent witness cutoffs suffice for the exact list, without
sorting all pair rows or redoing the large global classification. -/
def cheap (D : Finset ℕ) (a b z : ℕ) :=
 if a=6 ∧ b=4 ∧ z=10 then min (ForcedHigh.price D a b z) (cutFee D a b z 8)
 else if b=2 ∧ (z=10 ∨ z=14) then min (ForcedHigh.price D a b z) (cutFee D a b z 4)
 else ForcedHigh.price D a b z
def basePrice : GateWord → ℕ
  | []=>0
  | (a,b,z)::l => basePrice l + cheap (gatePivots l) a b z
theorem charge_best (D : Finset ℕ) (a b z : ℕ) : charge D a b z≤best D a b z z := by
  suffices ∀ ls,bounds D a b z ls≤best D a b z z from this _
  intro ls;induction ls with
  | nil => exact le_rfl
  | cons u ls ih => exact (min_le_right ..).trans ((min_le_right ..).trans ih)
theorem best_base (D : Finset ℕ) (a b z : ℕ) :
    ∀ n,best D a b z n≤ForcedHigh.price D a b z
  | 0=>le_rfl
  | n+1=>(min_le_right ..).trans (best_base D a b z n)
theorem best_cut (D : Finset ℕ) (a b z u : ℕ) :
    ∀ n,u<n → best D a b z n≤cutFee D a b z u
  | 0,h=>by omega
  | n+1,h=>by
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl|hl
    · exact min_le_left ..
    · exact (min_le_right ..).trans (best_cut D a b z u n hl)
theorem charge_cheap (D : Finset ℕ) (a b z : ℕ) : charge D a b z ≤ cheap D a b z := by
  apply (charge_best D a b z).trans
  unfold cheap
  split
  next h=> exact le_min (best_base ..) (best_cut _ _ _ _ _ _ (by omega))
  next => split
          next h=> exact le_min (best_base ..) (best_cut _ _ _ _ _ _ (by omega))
          next => exact best_base ..
theorem le_base : ∀ l, total l≤basePrice l
  | []=>le_rfl
  | (a,b,z)::l=>Nat.add_le_add (le_base l) (charge_cheap (gatePivots l) a b z)
set_option maxRecDepth 16384
set_option maxHeartbeats 4800000
theorem exact32_packed : ∀ l∈listed32,
   basePrice l+((gatePivots l).filter (fun i=>i≤56)).card=57 := by decide +kernel
theorem budget32 {l : GateWord} (hl:l∈listed32) :
    total l+((gatePivots l).filter (fun i=>i≤56)).card≤57 :=
  (Nat.add_le_add_right (le_base l) _).trans_eq (exact32_packed l hl)
#print axioms budget32
end MF25.ChapterSix.ZeroSlack


namespace MF25.ChapterSix.ZeroSlack
open Polynomial Set StructureCompetition.PencilSelection MF25.ChapterSix.MainBudget MF25.ChapterSix.RealHistory
open scoped Polynomial
noncomputable section
theorem exchange {n : ℕ} {v : Fin n → ℝ} {t : Finset ℝ}
    (hi : AlgebraicIndependent ℚ v) (hr : ∀ i, v i∈scalars t) (hk : t.card≤n)
    {a : ℝ} (ha : a∈scalars t) : IsAlgebraic (Algebra.adjoin ℚ (range v)) a := by
  let M := AlgebraicIndependent.matroid ℚ ℝ
  have hv : M.Indep (range v) := AlgebraicIndependent.matroid_indep_iff.mpr
    ((algebraicIndependent_subtype_range hi.injective).mpr hi)
  have bound : M.eRk (M.closure (t : Set ℝ)) ≤ M.eRk (range v) := by
    rw [M.eRk_closure_eq,hv.eRk_eq_encard,hi.injective.encard_range,
        ENat.card_eq_coe_fintype_card,Fintype.card_fin]
    exact (M.eRk_le_encard _).trans (by rw [Set.encard_coe_eq_coe_finsetCard];exact_mod_cast hk)
  have inCl {a : ℝ} (ha : a ∈ scalars t) : a∈M.closure (t : Set ℝ) := by
    unfold M
    rw [AlgebraicIndependent.matroid_closure_eq]
    exact (Subalgebra.mem_algebraicClosure _ _).mpr (scalar_algebraic ha)
  have sub : range v ⊆ M.closure (t : Set ℝ) := by rintro _ ⟨i,rfl⟩;exact inCl (hr i)
  have same := (M.isRkFinite_of_finite (finite_range v)).closure_eq_closure_of_subset_of_eRk_ge_eRk sub bound
  rw [M.closure_closure] at same
  have this : a∈M.closure (range v) := same.symm ▸ inCl ha
  unfold M at this
  rw [AlgebraicIndependent.matroid_closure_eq] at this
  exact (Subalgebra.mem_algebraicClosure (Algebra.adjoin ℚ (range v)) ℝ).mp this
theorem terminal {l : GateWord} {V : Reg} {p : ℝ[X]} (h : GateHistory l V) (hp : p∈V)
    (hd : p.natDegree=56) (hi : AlgebraicIndependent ℚ (fun i : Fin 57=>p.coeff i.val))
    (budget : total l+((gatePivots l).filter (fun i=>i≤56)).card≤57) :
    ∃ e : ℕ→ℝ[X], GateRows V (gatePivots l) e ∧ ∀ j∈gatePivots l, ∀ n,
       IsAlgebraic (Algebra.adjoin ℚ (range (fun i : Fin 57=>p.coeff i.val))) ((e j).coeff n) := by
  obtain ⟨⟨e,s,hg,hr,hk⟩,_⟩ := exact_budget h
  let A := (gatePivots l).filter (fun i=>i≤56)
  let t := recordRows s A p
  have hh : Known t p := by
    refine (hr.mono (incl_record ..)).recover hg hp ?_
    intro i hi
    rcases le_or_gt i 56 with hu|hu
    · exact record_known _ _ (Finset.mem_filter.mpr ⟨hi,hu⟩)
    rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt hu)]
    exact (scalars t).zero_mem
  exact ⟨e,hg,fun j hj n => exchange hi (fun i=>hh i.val)
    ((record_size s A p).trans ((Nat.add_le_add_right hk _).trans budget))
    ((hr.mono (incl_record s A p)) j hj n)⟩
theorem terminal32 {l : GateWord} (hl:l∈listed32) {V : Reg} {p : ℝ[X]} (h : GateHistory l V) (hp : p∈V)
    (hd : p.natDegree=56) (hi : AlgebraicIndependent ℚ (fun i : Fin 57=>p.coeff i.val)) :
    ∃ e : ℕ→ℝ[X], GateRows V (gatePivots l) e ∧ ∀ j∈gatePivots l, ∀ n,
       IsAlgebraic (Algebra.adjoin ℚ (range (fun i : Fin 57=>p.coeff i.val))) ((e j).coeff n) :=
  terminal h hp hd hi (budget32 hl)
#print axioms terminal32
#print axioms exchange
#print axioms terminal
end
end MF25.ChapterSix.ZeroSlack
