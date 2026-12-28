module

public import MatrixCertificates.MultiplicationRank32Model
public import Mathlib.LinearAlgebra.Vandermonde

@[expose] public section

namespace MultiplicationBudget.Rank32
open Chart Filter Topology Polynomial
open scoped Matrix
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

def weights (v : R33) (i : Fin 35) := (origin i : ℝ)+inp i v

def output (s : Shape) (v : R33) : ℝ[X] :=
  wire s (fun i=>Polynomial.C (weights v i)) X

def coordinates (s : Shape) (v : R33) (i : Fin 33) := (output s v).coeff i

private structure BPoly where
  val : ℝ[X]
  cap : ℕ
  bound : val.natDegree ≤ cap
private instance : One BPoly := ⟨⟨1,0,by simp⟩⟩
private instance : Add BPoly := ⟨fun a b=>⟨a.val+b.val,max a.cap b.cap,
  (natDegree_add_le ..).trans (max_le_max a.bound b.bound)⟩⟩
private instance : Mul BPoly := ⟨fun a b=>⟨a.val*b.val,a.cap+b.cap,
  (natDegree_mul_le ..).trans (Nat.add_le_add a.bound b.bound)⟩⟩

private structure Budget where
  n : ℕ
  deriving DecidableEq
private instance : One Budget := ⟨⟨0⟩⟩
private instance : Add Budget := ⟨fun a b=>⟨max a.n b.n⟩⟩
private instance : Mul Budget := ⟨fun a b=>⟨a.n+b.n⟩⟩
private def level (x : BPoly) : Budget := ⟨x.cap⟩
private theorem no_overflow (s : Shape) : (wire s (fun _=>(⟨0⟩:Budget)) ⟨1⟩).n=32 := by
  cases s <;> decide +kernel

theorem wire_degree (s : Shape) (p : Fin 35 → ℝ) :
    (wire s (fun k=>C (p k)) X).natDegree ≤ 32 := by
  let co (k : Fin 35) : BPoly := ⟨C (p k),0,by simp⟩
  let x : BPoly := ⟨X,1,by simp⟩
  have val := wire_map s BPoly.val (fun _ _=>rfl) (fun _ _=>rfl) co x
  change (wire s co x).val = wire s (fun k=>C (p k)) X at val
  have e := wire_map s level (fun _ _=>rfl) (fun _ _=>rfl) co x
  have cap : (wire s co x).cap = 32 := by
    change (level (wire s co x)).n = 32
    rw [e]
    exact no_overflow s
  simpa only [val,cap] using (wire s co x).bound

theorem output_deg (s : Shape) (v : R33) : (output s v).natDegree ≤ 32 :=
  wire_degree s (weights v)

theorem samples_eval (s : Shape) (v : R33) (i : Fin 33) :
    samples s v i = (output s v).eval (i.val:ℝ) := by
  have hw := wire_map s (fun g : Germ => g.f v)
    (fun _ _ =>rfl) (fun _ _=>rfl) gp (cst i.val)
  have he := wire_map s (Polynomial.eval (i.val:ℝ))
    (fun a b =>Polynomial.eval_add) (fun a b=>Polynomial.eval_mul)
    (fun k=>Polynomial.C (weights v k)) X
  change (wire s gp (cst i.val)).f v = _
  rw [hw]
  change wire s (weights v) (i.val:ℝ) = _
  simpa only [output,Function.comp_def,Polynomial.eval_C,Polynomial.eval_X] using he.symm

private def grid : Matrix (Fin 33) (Fin 33) ℝ :=
  Matrix.vandermonde fun i=>(i.val:ℝ)

private theorem sample_linear (s : Shape) (v : R33) : grid *ᵥ coordinates s v = samples s v := by
  funext i
  rw [samples_eval]
  have bound : (output s v).natDegree < 33 := (output_deg s v).trans_lt (by decide)
  change _ = (output s v).eval (i.val : ℝ)
  rw [Polynomial.eval_eq_sum_range' bound _]
  change (∑ j : Fin 33, ((i.val:ℝ)^j.val)*(output s v).coeff j.val) = _
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ=>((i.val:ℝ)^j)*(output s v).coeff j) 33]
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm ..

private theorem matrix_grid_inj {n : ℕ} (t : Fin n → ℝ) (ht : Function.Injective t) :
    Function.Injective (Matrix.vandermonde t).mulVec := by
  apply Matrix.mulVec_injective_of_isUnit
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  apply isUnit_iff_ne_zero.mpr
  exact Matrix.det_vandermonde_ne_zero_iff.mpr ht

private theorem grid_inj : Function.Injective grid.mulVec := by
  apply matrix_grid_inj
  intro i j h
  change (i.val:ℝ)=(j.val:ℝ) at h
  exact Fin.ext (by exact_mod_cast h)

/-- Openness in sampled evaluations transfers to the full 33 real
coefficients; the evaluation points are the distinct reals 0,...,32. -/
theorem coefficients_open_of_modular (s : Shape) (hu : IsUnit (jac s (ZMod 101)).det) :
    Set.range (coordinates s) ∈ 𝓝 (coordinates s 0) := by
  have hh := open_of_modular s hu
  have continuous : Continuous grid.mulVec := grid.mulVecLin.continuous_of_finiteDimensional
  have pre : grid.mulVec ⁻¹' Set.range (samples s) ∈ 𝓝 (coordinates s 0) := by
    apply continuous.continuousAt.preimage_mem_nhds
    rwa [sample_linear]
  apply Filter.mem_of_superset pre
  intro y hy
  obtain ⟨v,hv⟩ := hy
  exact ⟨v,grid_inj ((sample_linear s v).trans hv)⟩

end
end MultiplicationBudget.Rank32
