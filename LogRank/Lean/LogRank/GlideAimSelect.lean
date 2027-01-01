module

public import LogRank.GlideAimPrice

/-! Simultaneous gain for all allowed posterior directions on at least half the population. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.GlideAim

open Finset Real Matrix Jet Moment
open scoped Classical
variable {d a E f r t u k : ℕ}

open Sieve (Covered colRank charge cutScale)

variable {H L I J Z Y : Type} [Fintype H] [Fintype L] [Fintype I] [Fintype J] [Fintype Z]
    {F : Y → Matrix H J ℝ} {G : Y → Matrix H I ℝ} {B : Y → Matrix H L ℝ}
    {Q : Matrix Z (H × L) ℝ} {U V T : Finset Y}

def Escape (F : Matrix H J ℝ) (B : Matrix H L ℝ) (t d a k : ℕ) : Prop :=
  ∀ v : H → ℝ, Covered F t a v → Good B v ((t^d:ℕ):ℝ)⁻¹ k

def safe (U : Finset Y) (F : Y → Matrix H J ℝ) (B : Y → Matrix H L ℝ)
    (t d a k : ℕ) :=
  U.filter fun i => Escape (F i) (B i) t d a k

theorem select (hR : Budget d E f u t k)
    (h : Regular (charge t d a) (fun i => flat (G i)) U)
    (hgram : ∀ i, G i * (G i)ᵀ = F i * (F i)ᵀ)
    (hc : colRank F ≤ u^E) (hQ : Contractive Q)
    (hright : Right Q B U (colRank F) d t (u^f))
    {b : Y → Z → ℝ} (hb : ∀ i ∈ U, b i ⬝ᵥ b i ≤ 1)
    (he : ∀ i ∈ U, flat (B i) = Qᵀ *ᵥ b i)
    (hp : ∀ w : L → ℝ, w ⬝ᵥ w = 1 →
      avg U (fun i => probe Q (G i) w) ≤ ((t:ℝ)^(2*d+2*a+30))⁻¹) :
    U.card ≤ 2*(safe U F B t d a k).card := by
  by_contra hh
  let V := U.filter fun i => ¬ Escape (F i) (B i) t d a k
  have hV : V ⊆ U := filter_subset _ _
  have hcard : (safe U F B t d a k).card + V.card = U.card :=
    card_filter_add_card_filter_not _
  have hv (i : V) : ∃ v, Covered (F i) t a v ∧ ¬ Good (B i) v ((t^d:ℕ):ℝ)⁻¹ k := by
    have hx := (mem_filter.mp i.property).2
    exact not_forall.mp hx |>.imp fun _ ha => not_imp.mp ha
  choose v hvc hvg using hv
  have hw (i : V) := normalize hR.pos (hvg i) (hb i (hV i.property)) (he i (hV i.property))
  choose C c hw₁ hw₂ hw₃ hw₄ hw₅ using hw
  have hr := response_rank (Covered.rank hvc) hV hright
  rw [show ((u^f:ℕ):ℝ) = (u:ℝ)^f by exact Nat.cast_pow u f] at hr
  refine no_tests_flex (card_pos.mp (by omega : 0 < V.card)) hQ hR.base hR.precision hR.powers
    ((Covered.rank hvc).trans hc) hr (fun i => (hvc i).1) hw₁ hw₂ hw₃ hw₄ hw₅ ?_
  intro j
  have hl : (U.card : ℝ) ≤ 2 * V.card := by exact_mod_cast (by omega : U.card ≤ 2 * V.card)
  refine (family_tail hR h hgram hQ hV hvc (hw₁ j) (hp _ (hw₁ j))).trans ?_
  exact (mul_le_mul_of_nonneg_right hl (exp_pos _).le).trans_eq (by ring)

end LogRank.GlideAim
