module

public import LogRank.PolarDouble

/-! Only distinct profiles matter. A deficit smaller than the reciprocal profile count forces exactness. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Polar

open Finset Matrix LogRankConjecture Relay
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable {f : X → Y → Bool} {x y a b u v : ℝ}

theorem retains {U S : Finset X} (h : S ⊆ U) (hk : U.card < 4*m)
    (hs : (1-miss m)*U.card ≤ S.card) : U ⊆ S := by
  have hp : 0 < (4*(m:ℝ)) := by exact_mod_cast Nat.pos_of_ne_zero (by omega : 4*m ≠ 0)
  have h₀ : (U.card : ℝ) < 4*m := by exact_mod_cast hk
  have ht : miss m * U.card < 1 := by
    rw [miss,div_mul_eq_mul_div,one_mul,div_lt_one hp]
    exact h₀
  have hh : (U.card : ℝ) < S.card+1 := by linarith
  have hl : U.card < S.card+1 := by exact_mod_cast hh
  exact (eq_of_subset_of_card_le h (by omega)).symm.subset

variable [Fintype X] [Fintype Y]

theorem Frequent.protocol (h : Frequent f (1-miss m) (1-miss m) c)
    (hr : 2^(bitMatrix f).rank < 4*m) : Computes f c := by
  let a := Set.rangeFactorization f
  let b := Set.rangeFactorization (Function.swap f)
  let u := representative f
  let v := representative (Function.swap f)
  let U := univ.image u
  let V := univ.image v
  have hu : U.card < 4*m :=
    (card_image_le.trans (card_univ.trans_le (row_card f))).trans_lt hr
  have hv : V.card < 4*m :=
    (card_image_le.trans (card_univ.trans_le (column_card f))).trans_lt hr
  obtain ⟨S,T,hs,ht,hx,hy,P,hp,he⟩ := h U V
  obtain ⟨Q,hq,hg⟩ := pull_protocol P (u ∘ a) (v ∘ b)
  refine ⟨Q,?_,hq.trans_le hp⟩
  funext x y
  rw [hg]
  have h₁ : u (a x) ∈ S := retains hs hu hx (mem_image_of_mem _ (mem_univ _))
  have h₂ : v (b y) ∈ T := retains ht hv hy (mem_image_of_mem _ (mem_univ _))
  exact (he _ h₁ _ h₂).trans ((congrFun (representative_apply f (a x)) (v (b y))).trans
    (congrFun (representative_apply (Function.swap f) (b y)) x))

theorem seven (h : Frequent f (7/8) (7/8) c) :
    Computes f (c+2*height (commMatrix f).rank) := by
  have he : 7/8 = 1-miss 2 := by norm_num [miss]
  rw [he] at h
  exact (h.amplify (by decide) _).protocol
    ((Nat.pow_lt_pow_right (by decide : 1 < 2) (lt_two_height _)).trans_le
      (Nat.le_mul_of_pos_left _ (by decide)))

theorem surplus (h : Surplus f c u) (hu : 1 ≤ u*2^n) :
    detCommComplexity f ≤ c+64*(n+1)+2*height (commMatrix f).rank :=
  (seven (h.seven hu)).cost_le

end LogRank.Polar
