module

public import LogRank.SharedMenus

/-! An exact logarithmic clique size in an intersection of low-rank
graphs. Only one order and one number of layers are required per
rank cap. The intersection has no separate rank hypothesis. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Grid

open Finset LogRank.Positive Correlation
variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {f : X → Y → Bool} {b : Bool} {n m k D R : ℕ}

variable {t s N : ℕ}

variable {C A p : ℕ}

theorem Shared.mono (e : Shared R t n s) (hm : m ≤ s) : Shared R t n m := by
  intro g hs hd hr
  obtain ⟨l,hl⟩ := e g hs hd hr
  exact ⟨(Fin.castLEEmb hm).trans l,fun i j k => hl i _ _⟩

def LogClique (C : ℕ) : Prop :=
  ∃ A p : ℕ, ∀ R : ℕ, 0 < R → ∃ n : ℕ, 0 < n ∧ n ≤ A * height R^p ∧
    Shared R (layers C R) n (layers C R*n/C)

theorem EveryLayer.restrict (h : EveryLayer) (C : ℕ) : LogClique C := by
  obtain ⟨A,p,h⟩ := h
  refine ⟨A,p,fun R _ => ?_⟩
  obtain ⟨n,hp,hn,hl⟩ := h R
  exact ⟨n,hp,hn,(hl _).mono (Nat.div_le_self _ _)⟩

theorem depth_poly (hn : n ≤ A * height R^p) :
    depth R (16*n) ≤ (16*A+9) * height R^(max p 1+1) := by
  let h := height R
  let u := h^max p 1
  have hp : 1 ≤ h := height_pos _
  have ht : h ≤ u := by
    simpa only [pow_one] using Nat.pow_le_pow_right hp (le_max_right p 1)
  have he := hn.trans (Nat.mul_le_mul_left A (Nat.pow_le_pow_right hp (le_max_left p 1)))
  change n ≤ A*u at he
  change h*(16*n+4+h)+4 ≤ (16*A+9)*h^(max p 1+1)
  rw [pow_succ]
  change h*(16*n+4+h)+4 ≤ (16*A+9)*(u*h)
  nlinarith only [Nat.mul_le_mul_left h he,Nat.mul_le_mul_left h ht,ht,hp,
    Nat.mul_le_mul_left u hp]

theorem LogClique.claim (h : LogClique C) (hC : 0 < C) : Claim := by
  obtain ⟨A,p,h⟩ := h
  refine claim_iff_polyCost.mpr ⟨16*A+9,max p 1+1,fun X Y _ _ f => ?_⟩
  let r := (bitMatrix f).rank
  by_cases hr : 0 < r
  · obtain ⟨n,hp,hn,he⟩ := h r hr
    exact (at_log hC hr hp he X Y f le_rfl).weaken (depth_poly hn)
  apply (computes_rank_succ f).weaken
  apply le_trans _ (Nat.le_mul_of_pos_right (16*A+9) (pow_pos (height_pos _) _))
  change r+1 ≤ 16*A+9
  omega

theorem claim_iff_log_clique (hC : 0 < C) : Claim ↔ LogClique C :=
  ⟨fun h => (all_layers (claim_iff_menus.mp h)).restrict C,fun h => h.claim hC⟩

theorem claim_iff_every_layer : Claim ↔ EveryLayer :=
  ⟨fun h => all_layers (claim_iff_menus.mp h),
    fun h => (h.restrict 1).claim (by decide)⟩

end LogRank.Grid
