module

public import LogRank.JointPickRestrict

/-! One rectangle simultaneously keeps both covariances stable, with a relative density bound even for a rare color. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.JointPick

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real
variable {t L s ε θ : ℝ}

variable {f : X → Y → Bool} {w : Bool} {S U : Finset X} {T V : Finset Y} {p : ℝ}
open Moment

variable [Fintype I] [Fintype J] {z : Matrix X I ℝ} {v : Matrix Y J ℝ}

open StatePick (merit view avg_bounded avg_rank log_scale from_log)

variable [Fintype X] [Fintype Y]

structure Prepared (f : X → Y → Bool) (z : Matrix X I ℝ) (v : Matrix Y J ℝ)
    (w : Bool) (n : ℕ) (s ε : ℝ) : Prop where
  lower : s ≤ rate f w univ univ
  upper : rate f w univ univ ≤ 1/2
  left : Tracks z univ n ε
  right : Tracks v univ n ε
  floor : Floor f w univ univ n ε

theorem Prepared.swap (h : Prepared f z v w n s ε) :
    Prepared (Function.swap f) v z w n s ε :=
  ⟨by rw [reverse];exact h.lower,by rw [reverse];exact h.upper,h.right,h.left,h.floor.swap⟩

theorem choose_pair [Nonempty X] [Nonempty Y]
    (hz : Bounded z k) (hv : Bounded v k) (ht : 0 < t) (hl : 0 < L)
    (hs : 0 < s) (ha : s ≤ 1) (hb : 1 ≤ (2:ℝ)^b*s)
    (he : 0 ≤ ε) (hn : 4*(1+(n:ℝ)) ≤ t*ε^2)
    (hp : 2*(2*t*(1+k)+2*n) ≤ L*ε)
    (hd : 2*t*(1+k)+L*(b+1:ℝ) ≤ d)
    (hg : ∀ S : Finset X, ∀ T : Finset Y, Fintype.card X ≤ 2^(2*d)*S.card →
      Fintype.card Y ≤ 2^(2*d)*T.card → ∀ w, s ≤ rate f w S T) :
    ∃ (w : Bool) (S : Finset X) (T : Finset Y), S.Nonempty ∧ T.Nonempty ∧
      Fintype.card X ≤ 2^(2*d)*S.card ∧ Fintype.card Y ≤ 2^(2*d)*T.card ∧
      Prepared (block f S T) (StatePick.rows z S) (StatePick.rows v T) w n s ε := by
  obtain ⟨w,S,T,hu,hv',hS,hT,hc,h⟩ := select f z v t L s univ_nonempty univ_nonempty
  obtain ⟨h₁,h₂⟩ := keep hz hv ht.le hl.le hs ha hb hS hT univ_nonempty
    univ_nonempty hu hv' h hd
  rw [card_univ] at h₁ h₂
  have hx := hg S T h₁ h₂ w
  refine ⟨w,S,T,hS,hT,h₁,h₂,⟨?_,?_,?_,?_,?_⟩⟩
  · rwa [full_rate]
  · rw [full_rate];exact hc.minority hs hl hS hT
  · exact (hc.tracks hz.len ht he hs hl.le hT hn).restrict
  · exact (hc.swap.tracks hv.len ht he hs hl.le hS hn).restrict
  exact (hc.floor hz hv ht.le hl hs hx hS hT hp).restrict

end LogRank.JointPick
