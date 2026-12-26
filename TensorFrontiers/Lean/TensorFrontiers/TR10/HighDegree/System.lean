module

public import TensorFrontiers.TR10.HighDegree.Session
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! Choosing simultaneous normalization for all slots whose complements span. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Set Filter Topology Matrix Module
open scoped Classical

namespace TensorFrontiers.TR10.HighDegree

variable {d n r : ℕ}

theorem punctured {s : Set ℂ} (hs : s.Finite) (x : ℂ) :
    ∀ᶠ z in 𝓝[≠] x, z ∉ s := by
  have hn : ∀ᶠ z in 𝓝[≠] x, z ≠ x := self_mem_nhdsWithin
  have hother : ∀ᶠ z in 𝓝 x, z ∉ s \ {x} :=
    (hs.sdiff : (s \ {x}).Finite).isClosed.isOpen_compl.mem_nhds (by simp)
  filter_upwards [hn, hother.filter_mono nhdsWithin_le_nhds] with z hz h
  exact fun he => h ⟨he, hz⟩

theorem shift_inv (X : Sq r) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), (X + z • (1 : Sq r)).det ≠ 0 := by
  filter_upwards [punctured (Polynomial.finite_setOfPred_isRoot
    (Matrix.charpoly_monic (-X)).ne_zero) 0] with z hz
  have he : Matrix.scalar (Fin r) z = z • (1 : Sq r) := by
    ext i j
    by_cases h : i = j <;> simp [scalar_apply, h]
  change (-X).charpoly.eval z ≠ 0 at hz
  rwa [Matrix.eval_charpoly, he, sub_neg_eq_add, add_comm] at hz

variable {T : Tensor d n} {F : Frame T r} {i : Fin d} {b : Space n}

def Available (F : Frame T r) (i : Fin d) : Prop := ∃ b, Spanning F.m i b

/-- A single reference covector that is regular for every usable slot. -/
structure System (F : Frame T r) where
  c : Space n
  pick : ∀ i, Available F i → Session F i c

theorem Session.spans (U : Session F i b) : Spanning F.m i b := by
  let P := Submodule.span ℂ (Set.range (frozen F.m i b))
  let X := block (frozen F.m i b) U.c
  have hX : Function.Surjective X.mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr U.reg))
  apply top_unique
  intro v _
  obtain ⟨x, rfl⟩ := hX v
  rw [mat_sum]
  exact P.sum_mem fun j _ => P.smul_mem _ (Submodule.subset_span ⟨U.c j, rfl⟩)

theorem Session.near (U : Session F i b) :
    ∀ᶠ x in 𝓝 b, Spanning F.m i x := by
  have hn : (U.op b).det ≠ 0 := by simp
  filter_upwards [(U.cont.matrix_det.tendsto b).eventually_ne hn] with x hx
  exact (U.rebase x hx).some.spans

theorem Session.perturb (U : Session F i b) (x : Space n) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), Spanning F.m i (x + z • b) := by
  filter_upwards [shift_inv (U.op x)] with z hz
  exact (U.rebase _ (by rw [map_add, map_smul, U.base]; exact hz)).some.spans

theorem common (F : Frame T r) (I : Finset (Fin d)) :
    ∃ x, ∀ i ∈ I, Available F i → Spanning F.m i x := by
  induction I using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i I _ ih =>
    obtain ⟨x, hx⟩ := ih
    by_cases hi : Available F i
    · obtain ⟨b, hb⟩ := hi
      have hc : Continuous (fun z : ℂ => x + z • b) := by fun_prop
      have ht : Tendsto (fun z : ℂ => x + z • b) (𝓝[≠] 0) (𝓝 x) := by
        simpa using (hc.continuousWithinAt (s := {0}ᶜ) (x := 0)).tendsto
      have hh : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ j ∈ I, Available F j →
          Spanning F.m j (x + z • b) := by
        apply (Finset.eventually_all I).mpr
        intro j hj
        by_cases hj' : Available F j
        · filter_upwards [ht.eventually (session_of_spanning (hx j hj hj')).some.near]
            with z hz
          exact fun _ => hz
        exact Eventually.of_forall fun _ he => (hj' he).elim
      obtain ⟨z, hz, hi'⟩ := (hh.and ((session_of_spanning hb).some.perturb x)).exists
      refine ⟨x + z • b, fun j hj => ?_⟩
      rcases mem_insert.mp hj with rfl | hj
      · exact fun _ => hi'
      exact hz _ hj
    · refine ⟨x, fun j hj => ?_⟩
      rcases mem_insert.mp hj with rfl | hj
      · exact fun hh => (hi hh).elim
      exact hx _ hj

theorem system_exists (F : Frame T r) : Nonempty (System F) := by
  obtain ⟨x, hx⟩ := common F univ
  exact ⟨⟨x, fun j hj => (session_of_spanning (hx j (mem_univ _) hj)).some⟩⟩

namespace System

variable (S : System F)

def R (i : Fin d) : Space n →ₗ[ℂ] Sq r :=
  if h : Available F i then (S.pick i h).op else 0

theorem R_eq (hi : Available F i) : S.R i = (S.pick i hi).op := dite_eq_left hi

theorem R_base (hi : Available F i) : S.R i S.c = 1 := by rw [S.R_eq hi, Session.base]

theorem R_lim (hi : Available F i) (x : Space n) :
    Tendsto (fun s => F.raw s i S.c x) atTop (𝓝 (S.R i x)) := by
  rw [S.R_eq hi]
  exact Session.raw_lim _ _

theorem R_step (hi : Available F i) (x : Space n) (w : Config d n) :
    F.m (Function.update w i x) = S.R i x *ᵥ F.m (Function.update w i S.c) := by
  rw [S.R_eq hi]
  exact Session.action _ _ _

theorem R_word (hi : Available F i) (w : Config d n) :
    F.m w = S.R i (w i) *ᵥ F.m (Function.update w i S.c) := by
  simpa only [Function.update_eq_self] using S.R_step hi (w i) w

theorem R_comm (i j : Fin d) (x y : Space n) : Commute (S.R i x) (S.R j y) := by
  unfold R
  split
  · split
    · exact Session.commute _ _ _ _
    · simp
  · simp

theorem R_invertible (hx : Spanning F.m i b) : (S.R i b).det ≠ 0 := by
  rw [S.R_eq ⟨b, hx⟩]
  exact Session.invertible _ _ hx

end System

end TensorFrontiers.TR10.HighDegree
