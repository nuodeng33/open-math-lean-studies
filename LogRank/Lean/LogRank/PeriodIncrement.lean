module

public import LogRank.PeriodCoset

/-! A quantitative density increment from a matrix-valued response gap. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Periods

open Finset Matrix Compression Moment
open scoped Classical
variable {A B I J G X Y : Type} [Fintype A] [Fintype B] [Fintype I] [Fintype J]
  [Fintype G] [Fintype X] [Fintype Y] {p q k t n : ℕ}

variable [AddCommGroup G]
variable {χ : I → G → ℝ} {H : AddSubgroup G} {S U : Finset G}

variable {B : Finset G} {F : G → Matrix J J ℝ} {v : G → J → ℝ}

theorem flat_response (hG : Spread.Binary G) (hb : B.Nonempty)
    (hd : ∀ t, Fintype.card G * (sectionAt B H t).card ≤ 2 * B.card * (points H).card)
    (hn : ∀ x y, 0 ≤ response (F x) (v y))
    (hl : ∀ x, avg S (fun y => response (F x) (v y)) ≤ 1/32)
    (a : G) :
    read S v (smooth (points H) (smooth B F)) a ≤ 1/16 := by
  have hu (y : G) :
      response (smooth (points H) (smooth B F) (y+a)) (v y) ≤
        2 * avg univ (fun t => response (F t) (v y)) := by
    have he := subgroup_mean hG hb hd
      (f := fun t => response (F (t+(y+a))) (v y)) (fun t => hn _ _)
    have hx := avg_move (y+a) (fun t => response (F t) (v y))
    rw [hx] at he
    simp only [smooth_response]
    refine le_trans (le_of_eq ?_) he
    apply avg_congr
    intro x _
    apply avg_congr
    intro b _
    rw [add_assoc (y+a),add_comm (y+a)]
  apply (avg_mono (U := S) fun y _ => hu y).trans
  rw [avg_mul,avg_comm]
  linarith only [avg_le univ_nonempty (fun x _ => hl x)]

theorem increment [Nonempty I] [Nonempty J] (hG : Spread.Binary G) (h : Signs χ)
    (hf : ∀ y, Contractive (F y)) (he : ∀ y, (F y)ᵀ = F y)
    (hb : B.Nonempty) (hn : Fintype.card G ≤ 2^n * B.card)
    (hs : S.Nonempty) (hd : Fintype.card G ≤ t * S.card)
    (ht : 4096 * t * Fintype.card J ≤ 2^(2*2^k))
    (hv : ∀ y ∈ S, en (v y) ≤ 1)
    (hnn : ∀ x y, 0 ≤ response (F x) (v y))
    (hl : ∀ x, avg S (fun y => response (F x) (v y)) ≤ 1/32)
    (hh : 1/8 ≤ read S v (smooth B F) 0) :
    ∃ (H : AddSubgroup G) (x : G),
      Fintype.card G ≤ 2^(2*(1+n*sampleSize (2^k))) * (points H).card ∧
      2 * B.card * (points H).card < Fintype.card G * (sectionAt B H x).card := by
  obtain ⟨K,V,hk,hu,hv'⟩ := common_periods hG h hf he hb hn hs hd ht hv
  rw [walk_swap] at hv'
  by_contra! ha
  have hc (x : G) : Fintype.card G * (sectionAt B K x).card ≤
      2 * B.card * (points K).card := ha K x hk
  have hr := walk_shift S V _ v hu _ (flat_response hG hb hc hnn hl) (2^k) 0
  linarith only [hr,hh,hv']

end LogRank.Periods
