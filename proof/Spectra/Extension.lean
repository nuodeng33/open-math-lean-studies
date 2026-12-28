module

public import MatrixCertificates.Degree31Result
public import Spectra.Possible
import all MatrixCertificates.Degree32SevenCost

/-! The one-step extension works for every positive budget, for either one or two new degrees. -/
@[expose] public section

namespace MultiplicationBudget.Spectra
open Polynomial

def Universal (m r : ℕ) : Prop :=
  ∀ p : ℝ[X], p.natDegree = r → Computes (inputs ℝ) m p

theorem Universal.mono {m n r : ℕ} (h : Universal m r) (hm : m ≤ n) : Universal n r :=
  fun p hp => pad (h p hp) hm

theorem Universal.one_more {m r : ℕ} (h : Universal m r) : Universal (m+1) (r+1) := by
  intro p hp
  have hd : p.divX.natDegree = r := by rw [natDegree_divX_eq_natDegree_tsub_one,hp]; omega
  have prog := (h p.divX hd).append_mul_input (z:=X) (Submodule.subset_span (by simp))
  have hc : C (p.coeff 0) ∈ inputs ℝ := by
    simpa [smul_eq_C_mul] using (inputs ℝ).smul_mem (p.coeff 0)
      (show (1:ℝ[X]) ∈ inputs ℝ from Submodule.subset_span (by simp))
  simpa only [divX_mul_X_add] using prog.add_original hc

theorem Universal.two_more {m r : ℕ} (h : Universal (m+1) r) :
    Universal (m+2) (r+2) := by
  intro p hp
  let q := p.divX.divX
  have hd : q.natDegree = r := by
    simp only [q,natDegree_divX_eq_natDegree_tsub_one,hp]
    omega
  have part : Computes squareInputs m q := after_square (h q hd)
  have sqr : (X:ℝ[X])*X ∈ squareInputs := Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  let low := C (p.divX.coeff 0)*X+C (p.coeff 0)
  have correction : low ∈ squareInputs := squareInputs_mem _ (by dsimp [low]; compute_degree!)
  have finish := (part.append_mul_input sqr).add_original correction
  have eq : q*(X*X)+low=p := by
    calc _ = (p.divX.divX*X+C (p.divX.coeff 0))*X+C (p.coeff 0) := by dsimp only [q,low]; ring
         _ = p := by rw [divX_mul_X_add,divX_mul_X_add]
  rw [eq] at finish
  have hx : (X:ℝ[X]) ∈ inputs ℝ := Submodule.subset_span (by simp)
  exact .gate hx hx finish

theorem initial {r : ℕ} (hr : r ≤ 1) : Universal 0 r := by
  intro p hp
  apply Computes.finish
  have one : (1:ℝ[X]) ∈ inputs ℝ := Submodule.subset_span (by simp)
  have xx : X ∈ inputs ℝ := Submodule.subset_span (by simp)
  rw [p.as_sum_range_C_mul_X_pow' (show p.natDegree < 2 by omega)]
  simpa [Finset.sum_range_succ,smul_eq_C_mul] using (inputs ℝ).add_mem
    ((inputs ℝ).smul_mem (p.coeff 0) one) ((inputs ℝ).smul_mem (p.coeff 1) xx)

theorem hole29 {p : ℝ[X]} (hp : p.natDegree = 29) {m : ℕ}
    (prog : Computes (inputs ℝ) m p) : 7 ≤ m := by
  by_contra! h
  exact no_degree_29_at_most_six (by omega) inputs_degree_le_one prog hp

end MultiplicationBudget.Spectra
