module

public import RankCompetition.TR05.MixedLog

/-!
Modewise signs and permutations act on the homogeneous mixed family.
A nonzero stable subspace must contain every coordinate vector.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset StructureCompetition.RealProjection
open scoped Classical
namespace RankCompetition.TR05.Group.Mixed

open RankCompetition.TR05.Group.Growth RankCompetition.TR05.Group.Block
variable {d k : ℕ} {n : Fin d → ℕ} {S : Finset (Fin d)}

theorem twist_mem {v : Cell n S → ℝ} (hv : v ∈ common wide k)
    (ε : Raw n S) (he : ∀ i j, ε i j * ε i j = 1) :
    twist ε v ∈ common wide k := by
  refine stable ((scale ε).prodMap LinearMap.id) ?_ _ ?_ hv
  · intro x
    refine Prod.ext ?_ rfl
    ext i j
    simp [scale,← mul_assoc,he]
  · intro x z
    refine ⟨z,?_⟩
    ext q
    simp [wide,scale,law,twist,prodCell,prod_mul_distrib]
    ring

theorem change_mem {v : Cell n S → ℝ} (hv : v ∈ common wide k)
    (a b : Cell n S) : changeVal a b v ∈ common wide k := by
  refine stable ((changeBase a b).prodMap (changeBase a b)) ?_ _ ?_ hv
  · intro x; ext i j <;> simp [changeBase]
  · intro x z
    exact ⟨((z.1.1,changeBase a b z.1.2),changeBase a b z.2),rfl⟩

theorem project {v : Cell n S → ℝ} (hv : v ∈ common wide k)
    (q : Cell n S) (s : Finset S) :
    (fun u : Cell n S => if ∀ i ∈ s, u i = q i then v u else 0) ∈ common wide k := by
  induction s using Finset.induction with
  | empty => simpa using hv
  | @insert i s hi ih =>
    let w (u : Cell n S) := if ∀ j ∈ s, u j = q j then v u else 0
    have hw : w ∈ common wide k := ih
    have ht := twist_mem hw (signs q i) (by intro j l; unfold signs; split <;> norm_num)
    have he : (fun u : Cell n S => if ∀ j ∈ insert i s, u j = q j then v u else 0) =
        (2:ℝ)⁻¹ • (w + twist (signs q i) w) := by
      ext u
      simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul,twist_at,forall_mem_insert]
      by_cases h : u i = q i
      · simp [h,w];ring
      · rw [ite_eq_right h,ite_eq_right (by simp [h])]
        ring
    rw [he]
    exact Submodule.smul_mem _ _ (Submodule.add_mem _ hw ht)
theorem full {v : Cell n S → ℝ} (hv : v ∈ common wide k) (hn : v ≠ 0) :
    ∀ a : Cell n S, Pi.single a (1:ℝ) ∈ common wide k := by
  obtain ⟨q,hq⟩ : ∃ q, v q ≠ 0 := by
    by_contra! hh
    exact hn (funext hh)
  have ht := project hv q univ
  intro a
  have he : Pi.single a (1:ℝ) =
      (v q)⁻¹ • changeVal q a (fun u : Cell n S =>
        if ∀ i ∈ univ, u i = q i then v u else 0) := by
    ext j
    have e : (∀ i ∈ (univ : Finset S), changeCell q a j i = q i) ↔ j = a := by
      constructor
      · intro h
        funext i
        have hh := congrArg (Equiv.swap (q i) (a i)) (h i (mem_univ i))
        simpa [changeCell] using hh
      · rintro rfl i _
        simp [changeCell]
    by_cases h : j = a
    · subst j
      have ea : changeCell q a a = q := funext fun i => by simp [changeCell]
      simp [changeVal,ea,hq]
    · simp only [changeVal,LinearMap.coe_mk,AddHom.coe_mk,Pi.smul_apply,
        e,ite_eq_right h,smul_eq_mul,mul_zero,Pi.single_eq_of_ne h]
  rw [he]
  exact Submodule.smul_mem _ _ (change_mem ht _ _)

end RankCompetition.TR05.Group.Mixed
