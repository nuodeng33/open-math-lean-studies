module

public import RankCompetition.TR05.JetCoefficients
public import RankCompetition.TR05.JetSpecial

/-!
Separate a chosen order of angular motion by reversing the row polynomial.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

open Polynomial RankCompetition.TR05.Group
variable {J Q : Type} [DecidableEq J] {m : ℕ}
    (a : J) (c : Fin m → J) (P : Q → ℝ[X]) (j : Fin m)

def reversed (t : ℝ) : J → Q → ℝ :=
  t^j.val • (Pi.single a (term P j.val) : J → Q → ℝ) +
    ∑ i ∈ univ.filter (fun i : Fin m => i.val ≤ j.val),
      t^(j.val-i.val) • contrast a (c i) (term P (j.val-i.val))

theorem reversed_poly : PMap (reversed a c P j) := by
  have h : IsPoly (fun x : ℝ => x) := IsPoly.linear LinearMap.id
  exact (PMap.smul (h.pow _) (PMap.const _)).add
    (PMap.sum _ (z:=fun (i : Fin m) (t : ℝ) =>
      t^(j.val-i.val) • contrast a (c i) (term P (j.val-i.val))) fun _ _ =>
        PMap.smul (h.pow _) (PMap.const _))

theorem reversed_at {t : ℝ} (ht : t ≠ 0) :
    reversed a c P j t = t^j.val • expansion a c t⁻¹ P j.val := by
  rw [reversed,expansion,smul_add,Finset.smul_sum]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  rw [smul_smul,inv_pow,← pow_sub₀ _ ht (mem_filter.mp hi).2]

theorem reversed_zero :
    reversed a c P j 0 =
      (0:ℝ)^j.val • (Pi.single a (term P j.val) : J → Q → ℝ) + contrast a (c j) (term P 0) := by
  rw [reversed,sum_eq_single_of_mem j (show j ∈ univ.filter (fun i : Fin m => i.val ≤ j.val) by simp)]
  · simp
  intro i hi hne
  have hh : i.val < j.val := lt_of_le_of_ne (mem_filter.mp hi).2 (Fin.val_injective.ne hne)
  rw [zero_pow (by omega : j.val - i.val ≠ 0),zero_smul]

theorem isolate_direction (M : ℝ → Submodule ℝ (J → Q → ℝ))
    (h : ∀ t : ℝ, t ≠ 0 → expansion a c t⁻¹ P j.val ∈ M t) :
    reversed a c P j 0 ∈ special M :=
  ⟨_,reversed_poly _ _ _ _,rfl,fun t ht => by
    rw [reversed_at _ _ _ _ ht]
    exact (M t).smul_mem _ (h t ht)⟩

end RankCompetition.TR05.Jet
