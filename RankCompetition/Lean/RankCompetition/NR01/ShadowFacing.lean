module

public import RankCompetition.NR01.ShadowTwoEnds

/-!
# Complementary spaces and exposing weights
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


/-- Both sides are valid intermediate lifts. The second contains all
linear relations on the first. -/
structure Facing (p : Pair n r) (V T : Submodule ℝ (Fin r → ℝ)) : Prop where
  left : Side p V
  right : Side p.flip T
  all : ∀ z : Fin r → ℝ, (∀ x ∈ V, weight z x = 0) → z ∈ T

omit [NeZero n] in
theorem facing_big (p : Pair n r) : Facing p p.enlarged p.flip.space :=
  ⟨side_big p,side_small _,fun _ h => p.row_span_of_kernel fun z hz => h z (p.ker_enlarged hz)⟩

omit [NeZero n] in
theorem facing_small (p : Pair n r) : Facing p p.space p.flip.enlarged := by
  refine ⟨side_small p,side_big _,?_⟩
  intro z h
  apply p.flip.ker_enlarged
  apply LinearMap.mem_ker.mpr
  funext i
  rw [opposite_weight,h _ (p.H_mem i),Pi.zero_apply]

theorem Facing.uniqueWeight (h : Facing p V T) (hn : 3 ≤ n) (ht : TwoEnds p.flip T i)
    {u : Fin r → ℝ} (hu : Feasible (normal p.flip T) p.flip.base u)
    (hz : weight u (p.H i) = 0) : UniqueWeight V u := by
  intro z hnn he
  have eq : p.flip.image z = p.flip.image u := by
    funext j
    rw [opposite_weight,opposite_weight,he _ (h.left.lo (p.H_mem _))]
  obtain ⟨hmem,hm,_⟩ := (h.right.feasible hn _).mp hu
  have hzmem : z ∈ T := by
    apply (T.sub_mem_iff_left hmem).mp
    apply h.all
    intro x hx
    rw [weight_apply]
    simp only [Pi.sub_apply,sub_mul,sum_sub_distrib,← weight_apply,he x hx,sub_self]
  have hzm : p.flip.mass z = 1 := by rw [Pair.mass,LinearMap.comp_apply,eq]; exact hm
  apply ht.injective h.right hn ((h.right.feasible hn _).mpr ⟨hzmem,hzm,hnn⟩) hu _ eq
  rw [eq,opposite_weight,hz]

theorem column_zeros (hn : 3 ≤ n) (i j : Fin n) :
    column i j = 0 ↔ j = i.rev ∨ j = i.rev+1 := by
  rw [column,Gon.symm,← Gon.rev_entry,zero_at hn]
  rfl

def exposing (p : Pair n r) (i : Fin n) : Fin r → ℝ :=
  (2:ℝ)⁻¹ • (p.U i.rev + p.U (i.rev+1))

theorem Side.exposing_feasible (h : Side p.flip T) (hn : 3 ≤ n) (i : Fin n) :
    Feasible (normal p.flip T) p.flip.base (exposing p i) := by
  apply (h.feasible hn _).mpr
  refine ⟨T.smul_mem _ (T.add_mem (h.lo (p.flip.H_mem _)) (h.lo (p.flip.H_mem _))),?_,?_⟩
  · have hm (k : Fin n) : p.flip.mass (p.U k) = 1 := p.flip.mass_H hn _
    rw [exposing,map_smul,map_add,hm,hm,smul_eq_mul]
    norm_num
  intro k
  exact mul_nonneg (by norm_num : (0:ℝ) ≤ (2:ℝ)⁻¹) (add_nonneg (p.u_nn _ k) (p.u_nn _ k))

theorem exposing_eq (p : Pair n r) (i : Fin n) {x : Fin r → ℝ} :
    weight (exposing p i) x = (2:ℝ)⁻¹ * (p.image x i.rev + p.image x (i.rev+1)) := by
  rw [weight_apply,p.image_apply,p.image_apply,exposing]
  simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul,mul_assoc,add_mul,sum_add_distrib,← mul_sum]

theorem exposing_zero (p : Pair n r) (hn : 3 ≤ n) (i : Fin n) :
    weight (exposing p i) (p.H i) = 0 := by
  rw [exposing_eq,p.image_H,(column_zeros hn i _).mpr (Or.inl rfl),
    (column_zeros hn i _).mpr (Or.inr rfl),add_zero,mul_zero]

theorem Side.exposed (h : Side p V) (hn : 3 ≤ n) (i : Fin n)
    {x : Fin r → ℝ} (hx : Feasible (normal p V) p.base x)
    (hz : weight (exposing p i) x = 0) : p.project x = root i := by
  obtain ⟨hm,hh,hp⟩ := (h.feasible hn _).mp hx
  rw [exposing_eq] at hz
  have he := (add_eq_zero_iff_of_nonneg (p.image_nn hp _) (p.image_nn hp _)).mp
    ((mul_eq_zero.mp hz).resolve_left (by norm_num))
  apply Gon.exposed hn i (h.hi hm) hh
  intro j hj
  rcases (column_zeros hn i j).mp hj with rfl|rfl
  · exact he.1
  exact he.2
end RankCompetition.NR01.Odd.Cubic
