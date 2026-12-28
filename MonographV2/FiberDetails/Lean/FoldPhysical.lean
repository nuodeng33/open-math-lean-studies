import FoldTransport

/-! A normalized basic program and its exact inverse equations. The first
scalar is the fold variable. The remaining entries pack the complement
and the pivot values of an arbitrary old readout. -/
namespace StructureCompetition.IsolatedGaps.BasicChart
open StructureCompetition StructureCompetition.PencilSelection StructureCompetition.RealProjection
open Polynomial Filter Topology
open scoped Polynomial
noncomputable section

def bare (l : Level) (x : Space l) := strip (refP l x) l (make x.2)

def raised (l : Level) (σ : Side) (c : ℝ) (x : Space l) : Space l :=
  (fold l σ c (bare l x) x.1,x.2)

def program (l : Level) (σ : Side) (c : ℝ) := push l σ ∘ raised l σ c

def recover (l : Level) (σ : Side) (s : ℝ) (y : Space l) : Space l :=
  (s,(pull l σ y).2)

variable (l : Level) (σ : Side) (c : ℝ) (x y : Space l) (s : ℝ)

lemma bare_valid : Bare l (bare l x) :=
  strip_bare _ _ ((make_height x.2).trans (by omega))

lemma output_residual :
    residual l σ (encode l 1 (push l σ x)) x.1 (fifth l (push l σ x)) = bare l x := by
  change strip _ l (header l x.1 1 + make (push l σ x).2 - header l x.1 1) = _
  rw [add_sub_cancel_left]
  change strip (actual l σ (changeBase l (actual l σ) (refP l) x)) l _ = _
  rw [move_actual,push,moved_poly,strip_move]
  rfl

lemma program_mem :
    encode l 1 (program l σ c x) ∈ family l σ c (bare l x) x.1 := by
  apply (family_iff (encode_head l 1 _) (bare_valid l x)).mpr
  exact ⟨output_residual l σ (raised l σ c x),rfl⟩

lemma recover_program : recover l σ x.1 (program l σ c x) = x := by
  rw [recover,program,Function.comp_apply,pull_push]
  rfl

lemma recover_residual :
    bare l (recover l σ s y) =
      residual l σ (encode l 1 y) y.1 (fifth l y) := by
  have h := output_residual l σ (pull l σ y)
  rw [push_pull] at h
  exact h.symm

theorem program_recover (h : s^2 = -test l σ c y) :
    program l σ c (recover l σ s y) = y := by
  have hr : raised l σ c (recover l σ s y) = pull l σ y := by
    apply Prod.ext
    · change fold l σ c (bare l (recover l σ s y)) s = y.1
      rw [fold_iff,recover_residual]
      rw [test,margin,neg_sub] at h
      exact h
    · rfl
  rw [program,Function.comp_apply,hr,push_pull]

theorem parameter_exact {b : ℝ[X]} (hb : Bare l b) :
    encode l 1 y ∈ family l σ c b s ↔
    ∃ x : Space l, x.1 = s ∧ bare l x = b ∧ program l σ c x = y := by
  constructor
  · intro h
    obtain ⟨he,hz⟩ := (family_iff (encode_head l 1 y) hb).mp h
    refine ⟨recover l σ s y,rfl,(recover_residual l σ y s).trans he,
      program_recover l σ c y s ?_⟩
    rw [test,margin,neg_sub,he]
    exact (fold_iff ..).mp hz
  rintro ⟨t,rfl,rfl,rfl⟩
  exact program_mem l σ c t

lemma program_test : -test l σ c (program l σ c x) = x.1 ^ 2 := by
  obtain ⟨he,hz⟩ := (family_iff (encode_head l 1 _) (bare_valid l x)).mp
    (program_mem l σ c x)
  rw [test,margin,neg_sub,he]
  exact ((fold_iff ..).mp hz).symm

lemma raised_smooth : ContDiff ℝ 1 (raised l σ c) := by
  have hb : Rows (bare l) := rows_strip (P := refP l) l
    (Rows.fixed (normal l 0 0 1).H) (Rows.fixed (normal l 0 0 1).L) (make_rows_snd l)
  have hr := Rows.radius_poly l σ (.const c) hb
  have hh : IsPoly (fun u : Space l => fold l σ c (bare l u) u.1) :=
    (IsPoly.const 3).add ((IsPoly.const σ.sign).mul
      (((IsPoly.const 1).sub hr).add (PMap.fst.scalar.pow 2)))
  exact (poly_smooth hh).prodMk contDiff_snd

lemma program_smooth : ContDiff ℝ 1 (program l σ c) :=
  (push_smooth l σ).comp (raised_smooth l σ c)

end
end StructureCompetition.IsolatedGaps.BasicChart
