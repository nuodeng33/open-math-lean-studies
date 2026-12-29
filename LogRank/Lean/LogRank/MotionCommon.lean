module

public import LogRank.MotionDiscard

/-! A common list of density increments for any number of orbits using the same matrix function. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Motion

open Finset Matrix Compression Moment Periods
open scoped Classical
variable {X Y Z Q : Type} {n k p q t h L d b c u m e r : ℕ}

variable {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I] {χ : I → G → ℝ}
  {K H : AddSubgroup G} {B S U : Finset G}
variable {J : Type} [Fintype J] {F : G → Matrix J J ℝ} {v : G → J → ℝ}

theorem baseline (hG : Spread.Binary G) (hb : B.Nonempty)
    (hd : ∀ t, Fintype.card G * (sectionAt B H t).card ≤ 2 * B.card * (points H).card)
    (hn : ∀ x y, 0 ≤ response (F x) (v y))
    (hs : S.Nonempty)
    (hl : ∀ y ∈ S, avg univ (fun x => response (F x) (v y)) ≤ 1/32)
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
  rw [avg_mul]
  linarith only [avg_le hs hl]


def increases (B : Finset G) (K : AddSubgroup G) :=
  ∃ a, 2 * B.card * (points K).card < Fintype.card G * (sectionAt B K a).card

def bits (n k : ℕ) := 2*(1+n*sampleSize (2^k))

def choices (d n k : ℕ) := (2*2^k+d+1)*bits n k

theorem common_list [Nonempty I] [Nonempty J] (hG : Spread.Binary G) (hχ : Signs χ)
    (hf : ∀ x, Contractive (F x)) (he : ∀ x, (F x)ᵀ = F x)
    (hnn : ∀ x w, 0 ≤ response (F x) w) (hl : Fintype.card J ≤ 2^d)
    (ht : 4096 * t * Fintype.card J ≤ 2^(2*2^k))
    (ht' : 4096 * t * 2^n ≤ 2^(2*2^k)) :
    ∃ D : Finset (AddSubgroup G), D.card ≤ 2^choices d n k ∧
      ∀ (B S : Finset G) (v : G → J → ℝ), B.Nonempty → Fintype.card G ≤ 2^n * B.card →
      S.Nonempty → Fintype.card G ≤ t * S.card →
      (∀ y ∈ S, en (v y) ≤ 1) →
      (∀ y ∈ S, avg univ (fun x => response (F x) (v y)) ≤ 1/32) →
      1/8 ≤ read S v (smooth B F) 0 →
      ∃ K ∈ D, indexAt K (bits n k) ∧ increases B K := by
  obtain ⟨D,hc,hw⟩ := dictionary hG hχ hf hl (2^k) (bits n k)
  refine ⟨D,hc,?_⟩
  intro B S v hb hn hs hd hv hlow hhigh
  obtain ⟨H,U,hH,hu,hu'⟩ := common_periods hG hχ hf he hb hn hs hd ht hv
  obtain ⟨K,hk,hk',hr⟩ := hw H hH
  refine ⟨K,hk,hk',?_⟩
  by_contra h
  unfold increases at h
  push Not at h
  have ha (a) : read S v (smooth (points H) (smooth B F)) a ≤ 1/16 + 1/64 :=
    (read_discard hG hχ hr hb hn hs hd ht' hv a).trans (add_le_add_left
      (baseline hG hb h (fun x y => hnn x (v y)) hs hlow a) _)
  have hb' := walk_shift S U _ v hu _ ha (2^k) 0
  rw [walk_swap] at hu'
  linarith only [hhigh,hu',hb']

end LogRank.Motion
