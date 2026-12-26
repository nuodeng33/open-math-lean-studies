module

public import RankCompetition.TR05.GrowthCore
public import RankCompetition.TR05.GroupBlock

/-!
Coordinate signs and permutations act on a homogeneous Segre chart.
The log-derivative parametrization keeps every action polynomial.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset StructureCompetition.RealProjection
open scoped Classical
namespace RankCompetition.TR05.Group


namespace Growth

open Block
variable {d k : ℕ} {n : Fin d → ℕ} {S : Finset (Fin d)}


abbrev Raw (n : Fin d → ℕ) (S : Finset (Fin d)) := ∀ i : S, Fin (n i) → ℝ

def prodCell (x : Raw n S) (q : Cell n S) : ℝ := ∏ i, x i (q i)

def law (x : Raw n S) : ℝ × Raw n S →ₗ[ℝ] (Cell n S → ℝ) where
  toFun z q := prodCell x q * (z.1 + ∑ i, z.2 i (q i))
  map_add' z w := by
    ext q; simp [sum_add_distrib];ring
  map_smul' c z := by
    ext q; simp [← mul_sum];ring

theorem law_poly (z : ℝ × Raw n S) : PMap (fun x : Raw n S => law x z) := by
  apply poly_pi
  intro q
  apply IsPoly.mul _ (.const (z.1 + ∑ i, z.2 i (q i)))
  exact poly_product univ (z:=fun i (x : Raw n S) => x i (q i)) fun i _ =>
    .linear (show Raw n S →ₗ[ℝ] ℝ from
      {toFun := fun x => x i (q i), map_add' := by intros; rfl, map_smul' := by intros; rfl})

def scale (ε : Raw n S) : Raw n S →ₗ[ℝ] Raw n S where
  toFun x i j := ε i j * x i j
  map_add' a b := by ext; simp [mul_add]
  map_smul' a b := by ext; simp [mul_left_comm]

def twist (ε : Raw n S) : (Cell n S → ℝ) →ₗ[ℝ] (Cell n S → ℝ) where
  toFun v q := prodCell ε q * v q
  map_add' a b := by ext; simp [mul_add]
  map_smul' a b := by ext; simp [mul_left_comm]

theorem twist_mem {v : Cell n S → ℝ} (hv : v ∈ common law k)
    (ε : Raw n S) (he : ∀ i j, ε i j * ε i j = 1) :
    twist ε v ∈ common law k := by
  refine stable (scale ε) ?_ _ ?_ hv
  · intro x
    ext i j
    simp [scale,← mul_assoc,he]
  · intro x z
    refine ⟨z,?_⟩
    ext q
    simp [scale,law,twist,prodCell,prod_mul_distrib,mul_assoc]

def signs (q : Cell n S) (i : S) : Raw n S :=
  fun l j => if l = i ∧ j ≠ q l then -1 else 1

theorem twist_at (v : Cell n S → ℝ) (q : Cell n S) (i : S) (u : Cell n S) :
    twist (signs q i) v u = (if u i = q i then 1 else -1) * v u := by
  change (∏ l : S, signs q i l (u l)) * _ = _
  rw [prod_eq_single i]
  · by_cases h : u i = q i <;> simp [signs,h]
  · intro j _ hj;simp [signs,hj]
  · simp

theorem project {v : Cell n S → ℝ} (hv : v ∈ common law k)
    (q : Cell n S) (s : Finset S) :
    (fun u : Cell n S => if ∀ i ∈ s, u i = q i then v u else 0) ∈ common law k := by
  induction s using Finset.induction with
  | empty => simpa using hv
  | @insert i s hi ih =>
    let w (u : Cell n S) := if ∀ j ∈ s, u j = q j then v u else 0
    have hw : w ∈ common law k := ih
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

end Growth
end RankCompetition.TR05.Group
