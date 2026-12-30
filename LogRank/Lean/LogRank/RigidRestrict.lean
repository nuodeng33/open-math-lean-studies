module

public import LogRank.RigidClique
public import LogRank.LayersAll

/-! Passing to any list of rows cannot increase the dimension added at a positive degree. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Rigid

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture Layers Layers.Split
variable {X Y Z : Type} {r k d n m s L : ℕ} {f : X → Y → Bool}

open Halo
variable [Fintype X]

def vanished (f : X → Y → Bool) (d : ℕ) (x : Z → X) :=
  degree f d ⊓ (LinearMap.funLeft ℝ ℝ x).ker

theorem partition (f : X → Y → Bool) (d : ℕ) (x : Z → X) :
    finrank ℝ (degree (f ∘ x) d) + finrank ℝ (vanished f d x) =
      finrank ℝ (degree f d) := by
  let U := degree f d
  let L := LinearMap.funLeft ℝ ℝ x
  have he := (L.domRestrict U).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,← U.finrank_map_subtype_eq,
    Submodule.map_comap_subtype] at he
  have hm : U.map L = degree (f ∘ x) d := by
    unfold U degree
    rw [Submodule.map_span,← Set.range_comp]
    rfl
  rw [hm] at he
  exact he

private theorem vanish_step [Nonempty Y] (f : X → Y → Bool) (d : ℕ) (x : Z → X) :
    finrank ℝ (vanished f d x) ≤ finrank ℝ (vanished f (d+1) x) := by
  obtain ⟨y⟩ := ‹Nonempty Y›
  let L := multiply ((Paths.signed f).col y)
  have hi : Function.Injective L := by
    intro p q h
    funext i
    have ht : Paths.signed f i y ≠ 0 := by
      intro h₀
      have hs := Angle.sign_square f i y
      rw [h₀] at hs
      norm_num at hs
    exact mul_left_cancel₀ ht (congrFun h i)
  rw [(Submodule.equivMapOfInjective L hi (vanished f d x)).finrank_eq]
  apply Submodule.finrank_mono
  rintro _ ⟨p,hp,rfl⟩
  constructor
  · change (Paths.signed f).col y * p ∈ _
    rw [mul_comm]
    exact degree_step hp.1 y
  apply LinearMap.mem_ker.mpr
  funext j
  have he : p (x j) = 0 := congrFun (LinearMap.mem_ker.mp hp.2) j
  change Paths.signed f (x j) y * p (x j) = (0:ℝ)
  rw [he,mul_zero]

def inc (f : X → Y → Bool) (k : ℕ) : ℕ :=
  finrank ℝ (degree f (k+1)) - finrank ℝ (degree f k)

theorem inc_restrict [Nonempty Y] (f : X → Y → Bool) (d : ℕ) (x : Z → X) :
    inc (f ∘ x) d ≤ inc f d := by
  have ha := partition f d x
  have hb := partition f (d+1) x
  have hh := vanish_step f d x
  unfold inc
  omega

end LogRank.Rigid
