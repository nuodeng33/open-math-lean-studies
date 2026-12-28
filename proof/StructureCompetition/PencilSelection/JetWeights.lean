module

public import StructureCompetition.PencilSelection.SeedFamily

/-!
# A preconditioned coefficient row

ONE-DIRECTION.md §1. Multiply a coefficient by one exact dyadic
weight, then accumulate the first 43 coefficients by linearity.
No lower or higher row is silently substituted.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

def jetScalar (a : ℤ) := (a:ℝ)/jetUnit

def scaleJet (a : ℤ) : DyadicJet := ⟨1,a,fun _ => 0,2^26,0,0⟩

def weightedCoeffs : List ℤ → ℝ[X] → ℝ
  | [],_ => 0
  | a::w,p => jetScalar a*p.coeff 0+weightedCoeffs w p.divX

def safeWeights (w : List ℤ) := ∀ a ∈ w, (a:ℤ).natAbs ≤ jetUnit*2^26

variable {p : SeedVector} {a : ℤ} {P : JetPoly} {f : SeedVector → ℝ[X]} {w : List ℤ}

theorem jetScalar_le (ha : a.natAbs ≤ jetUnit*2^26) : |jetScalar a| ≤ 2^26 := by
  have h : (a.natAbs:ℝ) ≤ (jetUnit:ℝ)*2^26 := by exact_mod_cast ha
  rw [Nat.cast_natAbs,Int.cast_abs] at h
  rw [jetScalar,abs_div,abs_of_pos jetUnit_pos,div_le_iff₀ jetUnit_pos,mul_comm]
  exact h

theorem weighted_model (ha : a.natAbs ≤ jetUnit*2^26) (p : SeedVector) :
    JetModels p (scaleJet a) (fun _ => jetScalar a) :=
  jet_constant p _ _ (by simp [scaleJet,DyadicJet.value,jetScale,jetScalar])
    (by simpa only [scaleJet,Nat.cast_pow,Nat.cast_ofNat] using jetScalar_le ha) (fun _ => rfl)

theorem weighted_eq (a : ℤ) (x : DyadicJet) :
    jetWeighted a x = jetMul (scaleJet a) x := by
  simp [jetWeighted,jetMul,scaleJet,Nat.add_comm]

theorem weighted_zero (w : List ℤ) : weightedCoeffs w 0 = 0 := by
  induction w with
  | nil => rfl
  | cons _ _ ih => simp [weightedCoeffs,ih]

theorem weighted_head (x : ℝ[X]) (v : ℝ) :
    weightedCoeffs (a::w) (X*x+C v) = jetScalar a*v+weightedCoeffs w x := by
  have he : (X*x).divX=x := by ext n;rw [coeff_divX,coeff_X_mul]
  rw [weightedCoeffs,coeff_add,coeff_X_mul_zero,coeff_C_zero,zero_add,
    divX_add,he,divX_C,add_zero]

theorem PolyModels.dot (h : PolyModels p P f) (hw : safeWeights w) :
    JetModels p (jetDot w P) (fun z => weightedCoeffs w (f z)) := by
  induction h generalizing w with
  | nil =>
    cases w <;> simp only [jetDot,weighted_zero] <;> exact models_nil _
  | cons ha _ ih =>
    cases w with
    | nil => exact models_nil _
    | cons a w =>
      simp only [jetDot,weighted_eq,weighted_head]
      exact ((weighted_model (hw a (by simp)) p).mul ha).add
        (ih (fun x hx => hw x (List.mem_cons_of_mem _ hx)))

theorem weighted_sum (w : List ℤ) (x : ℝ[X]) :
    weightedCoeffs w x = ∑ i ∈ Finset.range w.length,
      jetScalar (w[i]?.getD 0)*x.coeff i := by
  induction w generalizing x with
  | nil => simp [weightedCoeffs]
  | cons a w ih =>
    rw [weightedCoeffs,ih,List.length_cons,Finset.sum_range_succ',add_comm]
    simp only [coeff_divX,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some]

end
end StructureCompetition.PencilSelection
