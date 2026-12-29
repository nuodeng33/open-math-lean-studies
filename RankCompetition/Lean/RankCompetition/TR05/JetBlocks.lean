module

public import RankCompetition.TR05.JetHold
public import RankCompetition.TR05.JetScale
public import RankCompetition.TR05.JetFamily
public import RankCompetition.TR05.JetSmooth

/-!
Polynomial coordinates of a collection of truncated paths and their differential.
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

abbrev Data (b : I → ℕ) (K : Type) := Table b (K → ℝ)
abbrev Cost := ℝ[X] →ₗ[ℝ] ℝ

def input {q : ℕ} (x : Fin q → K → ℝ) (k : K) : ℝ[X] :=
  package q fun j => x j k

def item {q : ℕ} (S : Finset K) (x : Fin q → K → ℝ) : ℝ[X] :=
  ∏ k ∈ S, input x k

def vary {q : ℕ} (S : Finset K) (x u : Fin q → K → ℝ) : ℝ[X] :=
  ∑ k ∈ S, input u k * item (S.erase k) x

def total (A : Q → Finset K) (L : I → Cost) (x : Data b K) (w : Q) : ℝ :=
  ∑ i, L i (item (A w) (x i))

def coeffs (b : I → ℕ) (i : I) : Cost := lcoeff ℝ (b i - 1)

def output (A : Q → Finset K) (b : I → ℕ) : Data b K → Q → ℝ := total A (coeffs b)

omit [DecidableEq K] in
theorem input_family (i : I) (k : K) :
    Family (fun x : Data b K => input (x i) k)
      (fun (_ : Data b K) u => input (u i) k) := by
  refine Family.sum univ (p := fun j (x : Data b K) => C (x i j k) * X ^ j.val)
    (d := fun j (_ u : Data b K) => C (u i j k) * X^j.val) ?_
  intro j _
  let l : Data b K →ₗ[ℝ] ℝ := ⟨⟨fun x => x i j k,fun _ _ => rfl⟩,fun _ _ => rfl⟩
  refine Family.basic _ _ _ (IsPoly.linear l) ?_
  intro x u
  change HasDerivAt (fun s : ℝ => l (x + s • u)) (l u) 0
  simp only [map_add,map_smul,smul_eq_mul]
  simpa only [id_eq,one_mul] using!
    ((hasDerivAt_id (0:ℝ)).mul_const (l u)).const_add (l x)

theorem item_family (i : I) (S : Finset K) :
    Family (fun x : Data b K => item S (x i)) (fun x u => vary S (x i) (u i)) :=
  Family.product S (p := fun k (x : Data b K) => input (x i) k)
    (d := fun k (_ u : Data b K) => input (u i) k) fun k _ => input_family i k

omit [DecidableEq K] in
theorem total_poly {W : Type} [AddCommGroup W] [Module ℝ W] (A : Q → Finset K)
    (L : W → I → Cost) (hL : ∀ i p, IsPoly (fun w => L w i p))
    {g : W → Data b K} (hg : PMap g) : PMap (fun w => total A (L w) (g w)) := by
  apply poly_pi
  intro j
  exact IsPoly.sum univ (z := fun i w => L w i (item (A j) (g w i)))
    fun i _ => (item_family i (A j)).polynomial hg (fun w => L w i) (hL i)

omit [DecidableEq K] in
theorem fixed_poly (A : Q → Finset K) (L : I → Cost) :
    PMap (total (b := b) A L) :=
  total_poly A (fun _ => L) (fun _ _ => IsPoly.const _) PMap.id

theorem linearize (A : Q → Finset K) (L : I → Cost) (x u : Data b K) (w : Q) :
    fderiv ℝ (total A L) x u w =
      ∑ i, L i (vary (A w) (x i) (u i)) := by
  apply (line_value (fixed_poly A L) x u w).unique
  exact HasDerivAt.fun_sum fun i _ => (item_family i (A w)).line (L i) x u

end RankCompetition.TR05.Jet
