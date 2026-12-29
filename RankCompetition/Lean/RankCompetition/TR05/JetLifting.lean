module

public import RankCompetition.TR05.JetBlocks

/-!
Each ordinary tangent column is obtained by a polynomial perturbation of the path coefficients.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

open Polynomial RankCompetition.TR05.Group
variable {I K Q : Type} [Fintype I] [Fintype K] [Fintype Q] [DecidableEq K]
    {b : I → ℕ}

def readPoly (q : ℕ) (f : K → ℝ[X]) : Fin q → K → ℝ :=
  fun i k => (f k).coeff i.val

omit [Fintype K] [DecidableEq K] in
theorem input_coeff {q : ℕ} (f : K → ℝ[X]) (k : K) {d : ℕ} (hd : d < q) :
    (input (readPoly q f) k).coeff d = (f k).coeff d :=
  package_coeff q (fun j => (f k).coeff j.val) ⟨d,hd⟩

omit [Fintype K] [DecidableEq K] in
theorem input_cut {q : ℕ} (x : Fin q → K → ℝ) (k : K) {d : ℕ} (hd : q ≤ d) :
    (input x k).coeff d = 0 := by
  rw [input,package,← lcoeff_apply,map_sum]
  apply sum_eq_zero
  intro i _
  rw [lcoeff_apply,coeff_C_mul_X_pow,ite_eq_right (by omega)]

omit [Fintype K] [DecidableEq K] in
theorem input_exact {q : ℕ} (f : K → ℝ[X]) (k : K) (h : (f k).natDegree < q) :
    input (readPoly q f) k = f k := by
  ext i
  rcases lt_or_ge i q with hi|hi
  · exact input_coeff f k hi
  rw [input_cut _ _ hi,coeff_eq_zero_of_natDegree_lt (h.trans_le hi)]

omit [DecidableEq K] in
theorem input_eval {q : ℕ} (x : Fin q → K → ℝ) (k : K) (z : ℝ) :
    (input x k).eval z = value x z k := by
  simp only [input,package,eval_finsetSum,eval_mul,eval_pow,eval_X,eval_C,value,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm]

def marked (A : Q → Finset K) (x : K → ℝ) : (K → ℝ) →ₗ[ℝ] (Q → ℝ) where
  toFun w q := ∑ k ∈ A q, w k * ∏ i ∈ (A q).erase k, x i
  map_add' w u := by ext; simp [add_mul,sum_add_distrib]
  map_smul' c w := by ext; simp [mul_sum,mul_assoc]

omit [Fintype K] in
theorem marked_poly (A : Q → Finset K) (w : K → ℝ) :
    PMap (fun x => marked A x w) := by
  apply poly_pi
  intro q
  refine IsPoly.sum (A q) (z := fun k (x : K → ℝ) => w k * ∏ i ∈ (A q).erase k, x i) ?_
  exact fun _ _ => (IsPoly.const _).mul
    (poly_product _ (z:=fun i (x : K → ℝ) => x i) fun i _ => IsPoly.linear (LinearMap.proj (R := ℝ) (φ := fun _ : K => ℝ) i))

omit [Fintype Q] in
theorem at_mark {q a c : ℕ} (A : Q → Finset K) (x : Fin q → K → ℝ)
    (z s : ℝ) (hq : q = a+1+c) (hc : (a+1:ℝ)*z = c*s) (w : K → ℝ) (l : Q) :
    extractAt q z s (vary (A l) x
      (readPoly q (fun k => C (w k) * probe a c z s))) =
        marked A (value x z) w l := by
  change _ = ∑ k ∈ A l, w k * ∏ i ∈ (A l).erase k, value x z i
  rw [vary,map_sum]
  apply sum_congr rfl
  intro k _
  have hd : (C (w k) * probe a c z s).natDegree < q := by
    apply lt_of_le_of_lt (natDegree_C_mul_le _ _)
    unfold probe
    apply lt_of_le_of_lt natDegree_mul_le
    simp [hq]
  rw [input_exact (fun k => C (w k) * probe a c z s) k hd,mul_assoc,extract_C]
  subst q
  rw [probe_eval a c z s hc]
  simp only [item,eval_prod,input_eval]

theorem selected (A : Q → Finset K) (L : I → Cost) (x : Data b K)
    (i : I) (u : Fin (b i) → K → ℝ) (l : Q) :
    fderiv ℝ (total A L) x (Pi.single i u) l = L i (vary (A l) (x i) u) := by
  rw [linearize,sum_eq_single i]
  · rw [Pi.single_eq_same]
  · intro k _ hk
    rw [Pi.single_eq_of_ne hk]
    simp [vary,input,package]
  · simp

theorem capture (A : Q → Finset K) (L : I → Cost) (x : Data b K) (i : I)
    {a c : ℕ} {z s : ℝ} (hq : b i = a+1+c) (hc : (a+1:ℝ)*z = c*s)
    (he : L i = extractAt (b i) z s) :
    (marked A (value (x i) z)).range ≤ tangentImage (total A L) x := by
  rintro _ ⟨w,rfl⟩
  let u := readPoly (b i) fun k => C (w k) * probe a c z s
  refine ⟨Pi.single i u,?_⟩
  funext l
  exact (selected A L x i u l).trans (he.symm ▸ at_mark A (x i) z s hq hc w l)

end RankCompetition.TR05.Jet
