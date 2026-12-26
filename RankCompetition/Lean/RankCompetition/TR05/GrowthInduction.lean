module

public import RankCompetition.TR05.GrowthCore

/-!
If the blocks have no common vector up to the dimension threshold,
stationarity lets us adjoin one fixed full-rank block to the moving sum.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset StructureCompetition.RealProjection
open scoped Classical
namespace RankCompetition.TR05.Group


namespace Growth

variable {X D V : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup D] [Module ℝ D] [AddCommGroup V] [Module ℝ V]
    {m n : ℕ}
variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ D] [FiniteDimensional ℝ V]

omit [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X] [FiniteDimensional ℝ D] [FiniteDimensional ℝ V] in
theorem cons_injective {T : X → D →ₗ[ℝ] V} {a : X} {x : Fin n → X}
    (ha : Function.Injective (T a))
    (hx : Function.Injective (assemble T x))
    (he : (T a).range ⊓ (assemble T x).range = ⊥) :
    Function.Injective (assemble T (Fin.cons a x)) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro v hv
  let u (i : Fin n) := v i.succ
  have hz : T a (v 0) + assemble T x u = 0 := by
    rw [assemble_apply,Fin.sum_univ_succ] at hv
    simpa only [Fin.cons_zero,Fin.cons_succ,assemble_apply,u] using hv
  have h : T a (v 0) ∈ (T a).range ⊓ (assemble T x).range := by
    refine ⟨LinearMap.mem_range_self _ _,?_⟩
    rw [eq_neg_of_add_eq_zero_left hz]
    exact Submodule.neg_mem _ (LinearMap.mem_range_self _ _)
  rw [he] at h
  change T a (v 0) = 0 at h
  rw [h,zero_add] at hz
  have hu := hx (hz.trans (map_zero _).symm)
  funext i
  cases i using Fin.cases with
  | zero => exact ha (h.trans (map_zero _).symm)
  | succ j => exact congrFun hu j

theorem independent (T : X → D →ₗ[ℝ] V) (hp : ∀ u, PMap (fun x => T x u))
    {a : X} (ha : Function.Injective (T a))
    (hc : ∀ i < m, NoCommon T i) (hs : n + finrank ℝ D ≤ m + 1) :
    General (fun x : Fin n → X => Function.Injective (assemble T x)) := by
  induction n with
  | zero =>
    exact ⟨_,IsPoly.const 1,⟨0,one_ne_zero⟩,fun _ _ _ _ _ => Subsingleton.elim _ _⟩
  | succ n ih =>
    have he := avoid (T a).range hp (j:=n) hc
      (by rw [LinearMap.finrank_range_of_inj ha];omega)
    obtain ⟨x,hx,hi⟩ := ((ih (by omega)).and he).some
    exact general_injective (assemble T) (poly_assemble hp) (a:=Fin.cons a x)
      (cons_injective ha hx hi)

end Growth
end RankCompetition.TR05.Group
