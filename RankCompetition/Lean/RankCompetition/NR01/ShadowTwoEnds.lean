module

public import RankCompetition.NR01.ShadowExposed

/-!
# Injectivity on a projected edge with two preimage vertices
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Cubic

open Gon

variable {n : ℕ}

open Slice

variable {r d : ℕ} {W : Submodule ℝ (Fin r → ℝ)} {b : Fin r → ℝ}

variable {V T : Submodule ℝ (Fin r → ℝ)} [NeZero n] {p : Pair n r} {i : Fin n}


abbrev normal (p : Pair n r) (V : Submodule ℝ (Fin r → ℝ)) := V ⊓ p.mass.ker

structure Side (p : Pair n r) (V : Submodule ℝ (Fin r → ℝ)) : Prop where
  lo : p.space ≤ V
  hi : V ≤ p.enlarged

omit [NeZero n] in
theorem side_big (p : Pair n r) : Side p p.enlarged := ⟨p.subset_enlarged,le_rfl⟩

omit [NeZero n] in
theorem side_small (p : Pair n r) : Side p p.space := ⟨le_rfl,p.subset_enlarged⟩

theorem Side.no_ray (h : Side p V) (hn : 3 ≤ n) : NoRay (normal p V) :=
  fun z hz => p.big_no_ray hn z ⟨h.hi hz.1,hz.2⟩

theorem Side.feasible (h : Side p V) (hn : 3 ≤ n) (x : Fin r → ℝ) :
    Feasible (normal p V) p.base x ↔ x ∈ V ∧ p.mass x = 1 ∧ ∀ i, 0 ≤ x i := by
  rw [Feasible,normal,Submodule.mem_inf,V.sub_mem_iff_left (h.lo p.base_mem),
    LinearMap.mem_ker,map_sub,p.base_mass hn,sub_eq_zero,and_assoc]

theorem Side.columns (h : Side p V) (hn : 3 ≤ n) (i : Fin n) :
    Feasible (normal p V) p.base (p.H i) :=
  (h.feasible hn _).mpr ⟨h.lo (p.H_mem _),p.mass_H hn _,p.h_nn i⟩

/-- Two distinct vertex images suffice to distinguish all points in the
face when these are its only vertices. -/
def TwoEnds (p : Pair n r) (V : Submodule ℝ (Fin r → ℝ)) (i : Fin n) : Prop :=
  ∃ v w : Fin r → ℝ, p.image v ≠ p.image w ∧ p.mass v = 1 ∧ p.mass w = 1 ∧
    ∀ z : Points (normal p V) p.base, p.image z.val i = 0 → z.val = v ∨ z.val = w

omit [NeZero n] in
theorem image_weight (p : Pair n r) (x : Fin r → ℝ) (i : Fin n) :
    p.image x i = weight (p.U i) x := by rw [weight_apply,p.image_apply]

omit [NeZero n] in
theorem opposite_weight (p : Pair n r) (x : Fin r → ℝ) (i : Fin n) :
    p.flip.image x i = weight x (p.H i) := by
  rw [weight_apply,p.flip.image_apply]
  exact sum_congr rfl fun k _ => mul_comm (p.H i k) (x k)

theorem TwoEnds.injective (h : TwoEnds p V i) (hs : Side p V) (hn : 3 ≤ n)
    {x y : Fin r → ℝ} (hx : Feasible (normal p V) p.base x)
    (hy : Feasible (normal p V) p.base y)
    (hz : p.image x i = 0) (he : p.image x = p.image y) : x = y := by
  obtain ⟨v,w,hne,hv,hw,ends⟩ := h
  obtain ⟨j,hj⟩ : ∃ j, p.image v j ≠ p.image w j := by
    by_contra! hh
    exact hne (funext hh)
  let L := (LinearMap.proj j).comp p.image
  funext k
  let f : (Fin r → ℝ) →ₗ[ℝ] ℝ := (L v - L w) • LinearMap.proj k -
    v k • (L - L w • p.mass) - w k • (L v • p.mass - L)
  have vanish (z : Fin r → ℝ) (hm : p.mass z = 1) :
      f z = (L v - L w) * z k - v k * (L z - L w) - w k * (L v - L z) := by
    simp only [f,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,
      LinearMap.proj_apply,hm,mul_one]
  have vert (z : Points (normal p V) p.base) (hzi : p.image z.val i = 0) : f z.val = 0 := by
    rcases ends z hzi with e|e
    · rw [e,vanish v hv]; ring
    · rw [e,vanish w hw]; ring
  have eq (z : Fin r → ℝ) (hfeas : Feasible (normal p V) p.base z)
      (hz' : p.image z i = 0) : f z = 0 :=
    vanish_face (hs.no_ray hn) hfeas f fun u hu =>
      vert u ((image_weight p _ i).trans
        (weight_face (p.u_nn i) hfeas.2 ((image_weight p z i).symm.trans hz') hu))
  have e₁ := eq x hx hz
  have e₂ := eq y hy ((congrFun he i).symm.trans hz)
  rw [vanish _ ((hs.feasible hn _).mp hx).2.1] at e₁
  rw [vanish _ ((hs.feasible hn _).mp hy).2.1,show L y = L x from congrFun he.symm j] at e₂
  apply mul_left_cancel₀ (show L v - L w ≠ 0 from sub_ne_zero.mpr hj)
  linear_combination e₁ - e₂
end RankCompetition.NR01.Odd.Cubic
