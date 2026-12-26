module

public import RankCompetition.TR05.FanSystem

/-!
Polynomial dependence on the full tuple of tail points, the velocity
and the coefficient matrix. A local rank test has a nonvanishing minor.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Fan

open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
open RankCompetition.TR05.Confluence
variable {I J K Q L R M A B : Type}

variable (C : Chart K Q) (H : Labels I) (e : K) [Fintype Q]

theorem ray_poly (i : I) : PMap (fun x => ray C H x i) := by
  by_cases ha : i = H.a
  · simp only [ray,ite_eq_left ha]
    exact C.poly_val (PMap.proj H.b)
  by_cases hb : i = H.b
  · subst i
    simp only [ray,H.ne.symm,ite_false,ite_true]
    exact C.poly_der (PMap.proj H.b) (PMap.proj H.a)
  simp only [ray,ite_eq_right ha,ite_eq_right hb]
  exact C.poly_val (PMap.proj i)

theorem move_poly (i : I) (z : X I K) : PMap (fun x => move C H x i z) := by
  simp only [move_apply]
  by_cases ha : i = H.a
  · simp only [ha,ite_true]
    exact C.poly_der (PMap.proj H.b) (PMap.const _)
  by_cases hb : i = H.b
  · subst i
    simp only [H.ne.symm,ite_false,ite_true]
    exact (C.poly_der (PMap.proj H.b) (PMap.const _)).add
      (hess_poly C (PMap.proj H.b) (PMap.proj H.a) _)
  simp only [ite_eq_right ha,ite_eq_right hb]
  exact C.poly_der (PMap.proj i) (PMap.const _)

variable [Fintype I] [Fintype L]

theorem matrix_poly {Y : Type} [AddCommGroup Y] [Module ℝ Y]
    {f : Y → L → Q → ℝ} (h : ∀ j, PMap (fun x => f x j)) : PMap f := by
  let T : (L × Q → ℝ) →ₗ[ℝ] (L → Q → ℝ) :=
    { toFun := fun g i q => g (i,q), map_add' := by intros;rfl, map_smul' := by intros;rfl }
  have hp : PMap (fun x (p : L × Q) => f x p.1 p.2) :=
    poly_pi (fun p => h p.1 (LinearMap.proj p.2))
  exact (PMap.linear T).comp hp

theorem poly (T : Finset I) (w : Data L I K) :
    PMap (fun v : Data L I K => system C H e T v.1 v.2 w) := by
  apply PMap.prod _ (PMap.const (w.1 H.a e,fun i => if i ∈ T then 0 else w.1 i))
  apply matrix_poly
  intro j
  refine PMap.sum univ (z:=fun i (v : Data L I K) =>
    w.2 j i • ray C H v.1 i + v.2 j i • move C H v.1 i w.1) ?_
  intro i _
  have hp : IsPoly (fun v : Data L I K => v.2 j i) :=
    .linear (show Data L I K →ₗ[ℝ] ℝ from
      {toFun := fun v => v.2 j i, map_add' := by intros;rfl, map_smul' := by intros;rfl})
  exact (PMap.smul (.const _) ((ray_poly C H i).comp PMap.fst)).add
    (PMap.smul hp ((move_poly C H i w.1).comp PMap.fst))

section
variable {U V W Z : Type} [AddCommGroup U] [Module ℝ U]
  [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
  [AddCommGroup Z] [Module ℝ Z]

theorem partial_rank (T : U × V → W →ₗ[ℝ] Z) (hp : ∀ w, PMap (fun v => T v w))
    (x : U) (g : V) (hi : Function.Injective (T (x,g))) :
    General (fun v => Function.Injective (T (v,g))) := by
  have ht : PMap (fun y : U => (y,g)) := PMap.id.prod (PMap.const g)
  exact general_injective (fun y => T (y,g)) (fun w => (hp w).comp ht) (a:=x) hi

end

variable [Fintype K] {C H e} {T : Finset I} {x : X I K} {g : Coeff L I}

theorem Test.general (h : Test C H e T x g) :
    General (fun y => Test C H e T y g) :=
  partial_rank (fun v : Data L I K => system C H e T v.1 v.2) (poly C H e T) x g h

set_option maxHeartbeats 600000 in
theorem Test.whole (h : Test C H e T x g) :
    General (fun v : Data L I K => Test C H e T v.1 v.2) :=
  general_injective (fun v : Data L I K => system C H e T v.1 v.2) (poly C H e T) (a:=(x,g)) h

end RankCompetition.TR05.Fan
