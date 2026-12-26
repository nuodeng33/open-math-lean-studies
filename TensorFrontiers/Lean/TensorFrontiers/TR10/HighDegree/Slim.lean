module

public import TensorFrontiers.TR10.HighDegree.Lines

/-! A small one-slot image forces a rank-one relation on the reference hyperplane. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Set Filter Topology Matrix Module
open scoped Classical

namespace TensorFrontiers.TR10.HighDegree

variable {d n r : ℕ}

theorem plane_det {P : Plane r} (h : finrank ℂ P ≤ 1) {u v : Space r}
    (hu : u ∈ P) (hv : v ∈ P) (l k : Space r) :
    (l ⬝ᵥ u) * (k ⬝ᵥ v) = (l ⬝ᵥ v) * (k ⬝ᵥ u) := by
  by_cases he : u = 0
  · simp [he]
  have heq : Submodule.span ℂ {u} = P := by
    apply Submodule.eq_of_le_of_finrank_le
    · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu)
    rw [finrank_span_singleton he]
    exact h
  rw [← heq] at hv
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hv
  simp only [dotProduct_smul, smul_eq_mul]
  ac_rfl

variable {T : Tensor d n} {F : Frame T r} {i h : Fin d}

namespace Anchor

variable (U : Anchor F i)

def res (x : Config d n) (u : Space n) : ℂ :=
  ev T (Function.update x i (U.perp u))

theorem residual_low (x : Config d n) (hr : finrank ℂ (dirs F.m x {i}) ≤ 2)
    (hn : U.a ⬝ᵥ F.m (Function.update x i U.p) ≠ 0) :
    ∃ P : Plane r, finrank ℂ P ≤ 1 ∧
      ∀ u, F.m (Function.update x i (U.perp u)) ∈ P := by
  let V := dirs F.m x {i}
  let P := V ⊓ LinearMap.ker (dot U.a)
  have he : P < V := by
    apply lt_of_le_not_ge inf_le_left
    intro hl
    exact hn (hl (dirs_update (mem_singleton_self i) U.p)).2
  refine ⟨P, ?_, fun u => ⟨dirs_update (mem_singleton_self i) _, U.perp_eq x u⟩⟩
  have hh := Submodule.finrank_lt_finrank_of_lt he
  exact Nat.le_of_lt_succ (lt_of_lt_of_le hh hr)

theorem res_transport (S : System F) (ha : Available F h) (hhi : h ≠ i)
    (x : Config d n) (hx : (S.R h (x h)).det ≠ 0) (b u : Space n) :
    U.res (Function.update x h b) u =
      (F.l ᵥ* (S.R h b * (S.R h (x h))⁻¹)) ⬝ᵥ F.m (Function.update x i (U.perp u)) := by
  have hz : (S.R h ((Function.update x i (U.perp u)) h)).det ≠ 0 := by
    rwa [Function.update_of_ne hhi]
  rw [res, ← F.eval, Function.update_comm hhi, S.moved_value ha _ _ hz,
    Function.update_of_ne hhi, dotProduct_mulVec]

def Cross (h : Fin d) (x : Config d n) : Prop :=
  ∀ b c u v, U.res (Function.update x h b) u * U.res (Function.update x h c) v =
    U.res (Function.update x h b) v * U.res (Function.update x h c) u

theorem cross_low (S : System F) (ha : Available F h) (hhi : h ≠ i)
    (x : Config d n) (hr : finrank ℂ (dirs F.m x {i}) ≤ 2)
    (hn : U.a ⬝ᵥ F.m (Function.update x i U.p) ≠ 0)
    (hx : (S.R h (x h)).det ≠ 0) : U.Cross h x := by
  obtain ⟨P, hP, hv⟩ := U.residual_low x hr hn
  intro b c u v
  simp only [U.res_transport S ha hhi x hx]
  exact plane_det hP (hv u) (hv v) _ _

theorem coeff_generic :
    Generic (fun x => U.a ⬝ᵥ F.m (Function.update x i U.p) ≠ 0) := by
  have hc : Continuous fun x => U.a ⬝ᵥ F.m (Function.update x i U.p) :=
    continuous_const.dotProduct ((packet_cont F.E).comp (continuous_id.update _ continuous_const))
  have he : polyAlong (fun x => U.a ⬝ᵥ F.m (Function.update x i U.p)) := by
    have he' : polyAlong (fun x => U.a ⬝ᵥ F.m x) := by
      apply polyAlong.sum (fun j x => U.a j * F.m x j)
      intro j
      exact (polyAlong.constant _).mul (polyAlong.eval (fun w => F.E w j))
    exact he'.update _ _
  exact he.generic_ne hc ⟨U.z, U.nz⟩

theorem regular_generic (S : System F) (ha : Available F h) :
    Generic (fun x : Config d n => (S.R h (x h)).det ≠ 0) := by
  have hc : Continuous fun x : Config d n => (S.R h (x h)).det := by
    rw [S.R_eq ha]
    exact ((S.pick _ ha).cont.comp (continuous_apply h)).matrix_det
  apply generic_open (fun x hx => (hc.tendsto x).eventually_ne hx)
  intro x hn
  have ht : Tendsto (fun t : ℂ => Function.update x h (x h + t • S.c))
      (𝓝[≠] 0) (𝓝 x) := by
    have hu : Continuous (fun t : ℂ => Function.update x h (x h + t • S.c)) := by fun_prop
    simpa using (hu.continuousWithinAt (s := {0}ᶜ) (x := 0)).tendsto
  obtain ⟨t, hh, hv⟩ := ((ht.eventually hn).and (shift_inv (S.R h (x h)))).exists
  apply hh
  rwa [Function.update_self, map_add, map_smul, S.R_base ha]

theorem cross_extend {x : Config d n} (he : ∀ᶠ y in 𝓝 x, U.Cross h y) :
    ∀ w, U.Cross h w := by
  have hp (b u : Space n) : polyAlong fun y => U.res (Function.update y h b) u :=
    ((polyAlong.eval T).update i (U.perp u)).update h b
  intro w b c u v
  exact ((hp b u).mul (hp c v)).extend ((hp b v).mul (hp c u))
    (he.mono fun _ hy => hy b c u v) w

end Anchor

end TensorFrontiers.TR10.HighDegree
