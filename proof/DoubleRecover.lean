module
public import DoubleChartKernel

@[expose] public section

noncomputable section
open Polynomial Filter
open scoped Topology
namespace MF25.DoubleOrbit.Chart
variable {n : ℕ}
def poly (e : Term n) (z : V n) : Polynomial ℝ := e.ev X (fun i => C (z i))
def Term.bound : Term n → ℕ
  | .lit _ => 0 | .x => 1 | .param _ => 0
  | .add a b => max a.bound b.bound
  | .mul a b => a.bound+b.bound
  | .pow a k => k*a.bound

theorem poly_bound (e : Term n) (z : V n) : (poly e z).natDegree ≤ e.bound := by
  induction e with
  | lit c => change (c : Polynomial ℝ).natDegree ≤ 0; simp
  | x => exact natDegree_X_le
  | param i => exact (natDegree_C (z i)).le
  | add a b ha hb => exact (natDegree_add_le ..).trans (max_le_max ha hb)
  | mul a b ha hb => exact (natDegree_mul_le ..).trans (Nat.add_le_add ha hb)
  | pow a k ha => exact (natDegree_pow_le ..).trans (Nat.mul_le_mul_left k ha)

def pack (v : V n) : Polynomial ℝ := ∑ i : Fin n, C (v i)*X^i.val
def coords (n : ℕ) (p : Polynomial ℝ) : V n := fun i => p.coeff i.val

theorem pack_bound {d : ℕ} (v : V (d+1)) : (pack v).natDegree ≤ d := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_C_mul_le ..).trans ((natDegree_X_pow_le _).trans (by omega))

theorem coords_pack (v : V n) : coords n (pack v) = v := by
  funext i
  simp [coords,pack,coeff_C_mul,coeff_X_pow,←Fin.ext_iff]

theorem pack_coords {d : ℕ} (p : Polynomial ℝ) (h : p.natDegree ≤ d) :
    pack (coords (d+1) p) = p := by
  ext k
  by_cases hk : k < d+1
  · exact congrFun (coords_pack (coords (d+1) p)) ⟨k,hk⟩
  · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (pack_bound _) (by omega)),
        coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < k)]

theorem sample_eq (e : Term n) (z : V n) (i : Fin n) :
    chart e z i = (poly e z).eval (i.val:ℝ) := by
  change _ = Polynomial.evalRingHom (i.val:ℝ) (e.ev X (fun j => C (z j)))
  rw [Term.ev_map];simp [chart]

theorem sample_pack_cont : Continuous (fun v : V n => fun i : Fin n => (pack v).eval (i.val:ℝ)) := by
  apply continuous_pi; intro i
  simp only [pack,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]
  fun_prop

theorem coeff_open {d : ℕ} (e : Term (d+1)) (bd : e.bound ≤ d) {T : Set (V (d+1))}
    (h : chart e '' T ∈ 𝓝 (chart e 0)) :
    (fun z => coords (d+1) (poly e z)) '' T ∈ 𝓝 (coords (d+1) (poly e 0)) := by
  let f (v : V (d+1)) := fun i : Fin (d+1) => (pack v).eval (i.val:ℝ)
  have he : f (coords (d+1) (poly e 0)) = chart e 0 := by
    funext i; dsimp [f]; rw [pack_coords _ ((poly_bound ..).trans bd),sample_eq]
  have hf : Tendsto f (𝓝 (coords (d+1) (poly e 0))) (𝓝 (chart e 0)) :=
    he ▸ sample_pack_cont.continuousAt
  have near : f ⁻¹' (chart e '' T) ∈ 𝓝 (coords (d+1) (poly e 0)) := hf h
  apply Filter.mem_of_superset near
  rintro v ⟨z,hz,ev⟩
  have ep : poly e z = pack v := by
    apply eq_of_natDegree_lt_card_of_eval_eq _ _ (f:=fun i : Fin (d+1) => (i.val:ℝ))
      (fun i j eq => Fin.ext (Nat.cast_inj.mp eq))
    · intro i; rw [←sample_eq];exact congrFun ev i
    · simp only [Fintype.card_fin]; exact Nat.lt_succ_of_le
        (max_le ((poly_bound ..).trans bd) (pack_bound _))
  exact ⟨z,hz,(congrArg (coords (d+1)) ep).trans (coords_pack v)⟩
#print axioms coeff_open
end MF25.DoubleOrbit.Chart
