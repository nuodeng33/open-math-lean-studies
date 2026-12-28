module

public import LogRank.SpreadBook

/-! An exponential gap between the product budget for the compatible menus and the ordinary rectangle menus. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Spread

open Finset Real
open scoped Classical
variable {A B C D I G : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype I] [Fintype G]

open Matrix Module LogRankConjecture ProductGrowth
variable {X Y : Type} [Fintype X] [Fintype Y]
open StructureCompetition Angle

variable {n k : ℕ}

omit [Fintype X] [Fintype Y] in
theorem Divided.flip {f : X → Y → Bool} (h : Divided f n) : Divided (Function.swap f) n := by
  obtain ⟨P,Q,iP,iQ,p,q,u,v,hc,he⟩ := h
  refine ⟨Q,P,iQ,iP,q,p,fun y i => v i y,fun j x => u x j,?_,?_⟩
  · rwa [Nat.mul_comm]
  intro y x
  rw [add_comm]
  exact he x y

theorem two_sides (hn : 0 < n) (hk : 0 < k)
    (h : Extended (lookup (n := n)) k ∨ Completed (lookup (n := n)) k ∨
      Extended (Function.swap (lookup (n := n))) k ∨
      Completed (Function.swap (lookup (n := n))) k) :
    2^n ≤ k^516 := by
  apply lookup_lower hn
  rcases h with h|h|h|h
  · exact h.split
  · exact h.split hk
  · exact h.split.flip
  exact (h.split hk).flip

theorem lookup_menus (hn : 0 < n) :
    (∀ b, menuError (lookup (n := n)) b (2^(height n + (height (n+1) + 1))) = 0) ∧
    ∀ (R : InputL n → InputL n → Prop), (∀ x, R x x) →
    ∀ a b : ℕ, 0 < a → 0 < b → a*b < 2^n →
      1 ≤ max (error R a - W_inf (menu R) (goals (univ : Finset (InputL n))))
        (error (dual lookup R) b -
          W_inf (menu (dual lookup R)) (goals (univ : Finset (InputR n)))) := by
  constructor
  · intro b
    apply (covers_iff_menu _ _ (by positivity)).mp
    exact ((computes_iff _).mpr (lookup_cost n)).covers b
  intro R hr a b ha hb hh
  rw [available R hr,available _ (dual_refl _ _),sub_zero,sub_zero]
  by_contra! h
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp h
  obtain ⟨p,hp⟩ := decode ha h₁
  obtain ⟨q,hq⟩ := decode hb h₂
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have ht := lookup_lower hn (split_compatible _ hp hq)
  rw [Fintype.card_fin,Fintype.card_fin] at ht
  exact hh.not_ge ht

theorem coupled_extensions [Nonempty X] [Nonempty Y] (f : X → Y → Bool)
    (hk : 0 < k) {t : ℝ} (ht : 0 ≤ t) (hu : t < 1) :
    (Coupled f k t → Extended f k ∧ Completed f k) ∧
      (Extended f k ∨ Completed f k → Coupled f (k^516) t) := by
  rw [coupled_iff f ht hu,coupled_iff f ht hu]
  exact characterization f hk

end LogRank.Spread
