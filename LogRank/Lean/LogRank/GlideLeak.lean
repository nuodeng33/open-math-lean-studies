module

public import LogRank.GlideWindows
public import LogRank.GlideGate

/-! Small exceptional sets for every counterfactual word. Errors on
the actual observations can be arbitrary within the prescribed budget. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Glide

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture Echo Braid
variable {X Y Z I : Type} {f : X → Y → Bool} {a b d h k m n r s t : ℕ}
variable {W : Submodule ℝ (Y → ℝ)} {v w : Y → ℝ} {g : Y → Bool} {δ : ℝ}
variable {l : Fin t → X} {c : (Fin t → Bool) → ℝ}

open Literals LogRank.Bracket
variable [Fintype Y]

def spoil (g : Y → Bool) (u : Y → ℝ) (δ : ℝ) :=
  univ.filter fun y => δ < |bit (g y) - u y|

def Near (f : X → Y → Bool) (l : Fin t → X) (v : Y → ℝ) (c : (Fin t → Bool) → ℝ)
    (g : Y → Bool) (δ : ℝ) :=
  Braid.charge (bitMatrix f).rank t*
    (spoil g (fun y => v y+c (reply f l y)) δ).card < Fintype.card Y

def far (v : Y → ℝ) (δ : ℝ) :=
  univ.filter fun y => ¬∃ b : Bool, |bit b - v y| ≤ δ

def thin (r : ℕ) := 4*(r+1)^2

theorem error_set (hn : Near f l v c g δ) :
    thin (bitMatrix f).rank*(spoil g (fun y => v y+c (reply f l y)) δ).card < Fintype.card Y := by
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ ((show thin (bitMatrix f).rank ≤
    Braid.scale (bitMatrix f).rank by unfold thin Braid.scale;omega).trans
    (Nat.le_mul_of_pos_right _ (Nat.one_le_pow t _ (by unfold Bracket.rate;omega))))) hn

theorem rare (hl : Windows f W l) (hn : Near f l v c g δ)
    (b : Fin t → Bool) {p q : Y → ℝ} (hp : p ∈ W) (hq : q ∈ W)
    (h : ∀ y, 0 < p y → 0 < q y → ∀ b' : Bool, δ < |bit b'-(v y+c b)|) :
    thin (bitMatrix f).rank*(region p ∩ region q).card < Fintype.card Y := by
  by_contra! he
  apply (not_le_of_gt hn)
  apply (hl p hp q hq he b).trans
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro y hy
  obtain ⟨hy₀,hy₁⟩ := mem_filter.mp hy
  have hb : reply f l y = b := funext hy₁
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  change δ < |bit (g y) - (v y+c (reply f l y))|
  rw [hb]
  exact h y (in_region.mp (mem_inter.mp hy₀).1) (in_region.mp (mem_inter.mp hy₀).2) _

omit [Fintype Y] in
theorem offset (h₁ : 1 ∈ W) (hv : v ∈ W) (c : ℝ) : (fun y => v y+c) ∈ W := by
  have hc : (fun _ : Y => c) ∈ W := by
    convert W.smul_mem c h₁ using 1
    ext y
    simp
  exact W.add_mem hv hc

end LogRank.Glide
