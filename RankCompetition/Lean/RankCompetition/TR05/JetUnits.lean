module

public import RankCompetition.TR05.JetColumns

/-!
Passing to invertible coordinate paths simultaneously preserves every lower bound on the column rank.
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

omit [DecidableEq K] in
theorem unit_constants (hb : ∀ i, 0 < b i) :
    General (fun x : Data b K => ∀ i k, (input (x i) k).coeff 0 ≠ 0) := by
  have h (i : I) (k : K) : General (fun x : Data b K => (input (x i) k).coeff 0 ≠ 0) := by
    let j : Fin (b i) := ⟨0,hb i⟩
    let l : Data b K →ₗ[ℝ] ℝ :=
      ⟨⟨fun x => x i j k,fun _ _ => rfl⟩,fun _ _ => rfl⟩
    refine ⟨l,IsPoly.linear l,⟨fun _ _ _ => 1,one_ne_zero⟩,?_⟩
    intro x he
    have hc := package_coeff (b i) (fun r => x i r k) j
    change (package (b i) (fun r => x i r k)).coeff j.val ≠ 0
    rw [hc]
    exact he
  have ht := General.all (univ : Finset I)
    (P := fun i (x : Data b K) => ∀ k ∈ (univ : Finset K), (input (x i) k).coeff 0 ≠ 0)
    (fun i _ => General.all univ (P := fun k (x : Data b K) => (input (x i) k).coeff 0 ≠ 0) (fun k _ => h i k))
  exact ht.mono fun _ hx i k => hx i (mem_univ _) k (mem_univ _)

theorem with_inverses (A : Q → Finset K) (hb : ∀ i, 0 < b i) (f : Arrays b K) :
    ∃ x y : Arrays b K, (∀ i k, y i k * x i k = 1) ∧
      finrank ℝ (columns A hb f) ≤ finrank ℝ (columns A hb x) := by
  obtain ⟨z,hz⟩ := free_columns A hb f (le_refl _)
  obtain ⟨x,hm,hu⟩ := ((optimal (fixed_poly A (coeffs b))).and
    (unit_constants (K := K) hb)).some
  choose y hy using fun i k => red_inv (b i) (input (x i) k) (hu i k)
  refine ⟨path x,y,hy,?_⟩
  rw [← tangent_columns]
  exact hz.trans (hm z)

omit [Fintype K] [Fintype Q] [Fintype I] in
theorem scaled (A : Q → Finset K) (hb : ∀ i, 0 < b i) (f : Arrays b K)
    (i : I) (k : K) (v : Local (b i)) (q : Q) :
    col A hb f i k (v * f i k) q =
      if k ∈ A q then lastCoeff (b i) (hb i) (v * ∏ j ∈ A q, f i j) else 0 := by
  rw [col,mul_assoc]
  split
  · next h => rw [mul_prod_erase _ _ h]
  · rfl

end RankCompetition.TR05.Jet
