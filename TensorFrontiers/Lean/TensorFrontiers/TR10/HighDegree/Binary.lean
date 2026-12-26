module

public import TensorFrontiers.TR10.HighDegree.Slim

/-! The endpoint degeneracy reduces to two essential coordinates by symmetry and polynomial continuation. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Set Filter Topology Matrix Module
open scoped Classical

namespace TensorFrontiers.TR10.HighDegree

variable {d n r : ℕ}

variable {T : Tensor d n} {F : Frame T r} {i h : Fin d}

namespace Anchor

variable (U : Anchor F i)

theorem other_slot (hs : Symmetric T) (hhi : h ≠ i)
    {j : Fin d} (hji : j ≠ i) (w : Config d n) (b u : Space n) :
    U.res (Function.update w j b) u =
    U.res (Function.update (w ∘ Equiv.swap h j) h b) u := by
  rw [res, Function.update_comm hji, move_slot hs h j]
  have he : Function.update w i (U.perp u) ∘ Equiv.swap h j =
      Function.update (w ∘ Equiv.swap h j) i (U.perp u) := by
    rw [← Function.update_comp_eq_of_injective w (Equiv.swap h j).injective,
      Equiv.swap_apply_of_ne_of_ne hhi.symm hji.symm]
  rw [he, Function.update_comm hhi.symm, res]

theorem one_slot (hs : Symmetric T) (hhi : h ≠ i) (hc : ∀ x, U.Cross h x)
    (j : Fin d) (w : Config d n) (b u v : Space n) :
    U.res (Function.update w j b) u * U.res w v =
      U.res (Function.update w j b) v * U.res w u := by
  by_cases hji : j = i
  · subst j
    simp only [res, Function.update_idem, mul_comm]
  have he : U.Cross j w := by
    intro b c u v
    simp only [U.other_slot hs hhi hji]
    exact hc _ _ _ _ _
  simpa only [Function.update_eq_self] using he b (w j) u v

theorem pair (hs : Symmetric T) (hhi : h ≠ i) (hc : ∀ x, U.Cross h x)
    (w : Config d n) (v : Space n) (hne : U.res w v ≠ 0) (u : Space n)
    (y : Config d n) :
    U.res y u * U.res w v = U.res y v * U.res w u := by
  let mixAt (I : Finset (Fin d)) (z : Config d n) : Config d n :=
    fun j => if j ∈ I then z j else w j
  have hn : ∀ᶠ z in 𝓝 w, ∀ I, U.res (mixAt I z) v ≠ 0 := by
    apply eventually_all.mpr
    intro I
    have he : Continuous (mixAt I) := by
      apply continuous_pi
      intro j
      by_cases hj : j ∈ I
      · simpa only [mixAt, hj, ite_true] using (continuous_apply j : Continuous
          (fun z : Config d n => z j))
      simp only [mixAt, hj, ite_false]
      exact continuous_const
    have hu : Continuous (fun z => U.res (mixAt I z) v) := by
      have hE : Continuous (ev T) := by unfold ev weight; fun_prop
      exact hE.comp (he.update _ continuous_const)
    have hw : mixAt I w = w := by funext j; simp [mixAt]
    exact (hu.tendsto w).eventually_ne (by rw [hw]; exact hne)
  have hp (b c : Space n) : polyAlong (fun z => U.res z b * U.res w c) :=
    ((polyAlong.eval T).update i (U.perp b)).mul (polyAlong.constant _)
  apply (hp u v).extend (hp v u) (x := w) _ y
  filter_upwards [hn] with z hz
  have aux (I : Finset (Fin d)) :
      U.res (mixAt I z) u * U.res w v = U.res (mixAt I z) v * U.res w u := by
    induction I using Finset.induction_on with
    | empty =>
      rw [show mixAt ∅ z = w by funext j; simp [mixAt], mul_comm]
    | @insert j I hj ih =>
      have he : mixAt (insert j I) z = Function.update (mixAt I z) j (z j) := by
        funext t
        by_cases ht : t = j
        · simp [ht, mixAt]
        simp [ht, mixAt]
      rw [he]
      have hh := U.one_slot hs hhi hc j (mixAt I z) (z j) u v
      apply mul_left_cancel₀ (hz I)
      rw [← mul_assoc, mul_comm (U.res (mixAt I z) v) _, hh, mul_assoc, ih]
      ac_rfl
  have hu : mixAt univ z = z := by funext j; simp [mixAt]
  simpa only [hu] using aux univ

theorem binary_of_cross (hs : Symmetric T) (hhi : h ≠ i) (hc : ∀ x, U.Cross h x) :
    Binary T := by
  have hscalar : ∃ (b : Space n → ℂ) (q : Space n),
      ∀ z u, U.res z u = b u * U.res z q := by
    by_cases hel : ∃ w v, U.res w v ≠ 0
    · obtain ⟨w, v, hn⟩ := hel
      refine ⟨fun u => U.res w u / U.res w v, v, fun z u => ?_⟩
      rw [div_mul_eq_mul_div, eq_div_iff hn, U.pair hs hhi hc w v hn, mul_comm]
    push Not at hel
    exact ⟨fun _ => 0, 0, fun z u => by rw [hel z u, zero_mul]⟩
  obtain ⟨b, q, hb⟩ := hscalar
  refine ⟨i, U.alpha, b, U.p, U.perp q, ?_⟩
  intro w u
  let L := (evalML T).toLinearMap w i
  have he : L (u - U.alpha u • U.p) = b u * L (U.perp q) := hb w u
  change L (U.alpha u • U.p + b u • U.perp q) = L u
  rw [map_sub, map_smul, smul_eq_mul] at he
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← he, add_sub_cancel]

include U in
theorem thick (hs : Symmetric T) (hnb : ¬ Binary T) (ha : Available F h) (hhi : h ≠ i) :
    Generic (fun x => 3 ≤ finrank ℂ (dirs F.m x {i})) := by
  apply generic_open
  · intro x hx
    filter_upwards [dirs_open (packet_cont F.E) x {i}] with y hy
    exact hx.trans hy
  intro x hx
  let S := (system_exists F).some
  obtain ⟨y, hy⟩ := (U.coeff_generic.and (regular_generic S ha)) x _ hx
  apply hnb
  apply U.binary_of_cross hs hhi
  apply U.cross_extend (x := y)
  filter_upwards [hy] with z hz
  exact U.cross_low S ha hhi z (Nat.le_of_lt_succ (lt_of_not_ge hz.1)) hz.2.1 hz.2.2

end Anchor

end TensorFrontiers.TR10.HighDegree
