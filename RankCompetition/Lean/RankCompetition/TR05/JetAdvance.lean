module

public import RankCompetition.TR05.JetRolling

/-!
If the curve leaves the initial span, a translate gains at least one independent coefficient.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

open RankCompetition.TR05.Group RankCompetition.TR05.Confluence Polynomial
variable {Q D : Type} [Fintype Q] [NormedAddCommGroup D] [NormedSpace ℝ D]
    {F : Q → ℝ[X]} {T : D →ₗ[ℝ] (Q → ℝ)} {k : ℕ}

theorem slide_flat {x : ℝ}
    (h : rolling F x k ∈ (slide F T k x).range) : Flat (slide F T k) x 1 := by
  rintro ⟨u,c⟩
  let W (j : ↥(range k)) := ((j.val:ℝ)+1) • rolling F x (j.val+1)
  have hw (j : ↥(range k)) : W j ∈ (slide F T k x).range := by
    apply Submodule.smul_mem
    rcases (Nat.succ_le_of_lt (mem_range.mp j.property)).eq_or_lt with e|e
    · rw [show j.val+1=k from e]; exact h
    exact slide_mem _ _ _ _ e
  refine ⟨∑ j, c j • W j,Submodule.sum_mem _ (fun j _ =>
    Submodule.smul_mem _ _ (hw j)),?_⟩
  have he : HasDerivAt (fun t => T u + ∑ j, c j • rolling F t j.val)
      (∑ j, c j • W j) x :=
    (HasDerivAt.fun_sum (A:=fun j : ↥(range k) => fun t => c j • rolling F t j.val)
      (A':=fun j => c j • W j) (fun j _ =>
        (rolling_deriv F x j.val).const_smul (c j))).const_add _
  change HasDerivAt (fun t : ℝ => T u + ∑ j, c j • rolling F (x + t • (1:ℝ)) j.val) _ _
  have hh := he.scomp_of_eq 0 (straight x 1) (by simp)
  simpa only [Function.comp_def,smul_eq_mul,mul_one,one_smul] using hh

variable [FiniteDimensional ℝ D]

theorem slide_advance (hi : Apart T (range k) (term F))
    (ho : rolling F 1 0 ∉ (adjoin T (range k) (term F)).range) :
    ∃ t : ℝ, Apart T (range (k+1)) (rolling F t) := by
  have h0 : Function.Injective (slide F T k 0) := by
    unfold slide; rw [rolling_zero]; exact hi
  have hmax : Growth.Maximal (slide F T k) 0 := by
    intro t
    rw [LinearMap.finrank_range_of_inj h0]
    exact LinearMap.finrank_range_le _
  by_contra! ht
  have held (t : ℝ) (hm : Growth.Maximal (slide F T k) t) :
      rolling F t k ∈ (slide F T k t).range := by
    have ha : Apart T (range k) (rolling F t) := by
      have hd := hm 0
      rw [LinearMap.finrank_range_of_inj h0] at hd
      apply LinearMap.ker_eq_bot.mp
      exact Submodule.finrank_eq_zero.mp (by
        have he := (slide F T k t).finrank_range_add_finrank_ker; change
          finrank ℝ (slide F T k t).ker = 0; omega)
    by_contra he
    apply ht t
    have hh := ha.add (by simp : k ∉ range k) he
    have eq : @insert ℕ (Finset ℕ) (@instInsert ℕ (fun a b => Classical.propDecidable (a = b))) k (range k) =
        range (k+1) := by
      rw [range_add_one,show (fun a b : ℕ => Classical.propDecidable (a = b)) =
        (instDecidableEqNat : DecidableEq ℕ) from Subsingleton.elim _ _]
    rw [eq] at hh; exact hh
  have hh := flat_line (slide_poly F T k) hmax (fun t h => slide_flat (held t h)) 1
  apply ho
  rw [← rolling_zero F]
  refine hh ?_
  cases k with
  | zero =>
    have he : slide F T 0 1 = slide F T 0 0 := adjoin_congr T (by simp)
    exact held 1 (fun t => he.symm ▸ hmax t)
  | succ k => exact slide_mem _ _ _ _ (by omega)

end RankCompetition.TR05.Jet
