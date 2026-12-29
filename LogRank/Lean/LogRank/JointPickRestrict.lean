module

public import LogRank.JointPickPrice

/-! Convert the analytic optimizer into an actual restriction of the two input sets. -/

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

theorem all_ambient (S : Finset X) : ambient (univ : Finset ↥S) = S := by
  ext x
  rw [mem_ambient]
  exact ⟨by rintro ⟨i,_,rfl⟩; exact i.property,
    fun hx => ⟨⟨x,hx⟩,mem_univ _,rfl⟩⟩

theorem block_rate (f : X → Y → Bool) (w : Bool) (S : Finset X) (T : Finset Y)
    (A : Finset ↥S) (B : Finset ↥T) :
    rate (block f S T) w A B = rate f w (ambient A) (ambient B) := by
  rw [numerator,numerator,SignTest.miss_ambient,stable_ambient_card,stable_ambient_card]

theorem full_rate (f : X → Y → Bool) (w : Bool) (S : Finset X) (T : Finset Y) :
    rate (block f S T) w univ univ = rate f w S T := by
  rw [block_rate,all_ambient,all_ambient]

theorem Floor.restrict (h : Floor f w S T n ε) :
    Floor (block f S T) w univ univ n ε := by
  intro A _ B _ ha hb
  rw [full_rate,block_rate]
  rw [card_univ,Fintype.card_coe] at ha hb
  exact h _ (Sparse.ambient_subset _) _ (Sparse.ambient_subset _)
    (by rwa [stable_ambient_card]) (by rwa [stable_ambient_card])

theorem Floor.swap (h : Floor f w S T n ε) : Floor (Function.swap f) w T S n ε := by
  intro A ha B hb hw hg
  rw [reverse f w S T,reverse f w B A]
  exact h B hb A ha hg hw

theorem shift (S : Finset X) (A : Finset ↥S) (g : X → ℝ) :
    Moment.avg (ambient A) g = Moment.avg A (fun i => g i) := by
  rw [Moment.avg,Moment.avg,stable_ambient_card,ambient,sum_map]
  rfl

theorem full (S : Finset X) (g : X → ℝ) :
    Moment.avg S g = Moment.avg (univ : Finset ↥S) (fun i => g i) := by
  exact (congrArg (fun A => Moment.avg A g) (all_ambient S)).symm.trans (shift _ _ _)

theorem Tracks.restrict (h : Tracks z S n ε) :
    Tracks (StatePick.rows z S) univ n ε := by
  intro A _ hn hg D a ha hd
  rw [card_univ,Fintype.card_coe] at hg
  have hh : (ambient A).Nonempty := Finset.card_pos.mp (by rwa [stable_ambient_card,Finset.card_pos])
  have hv := h _ (Sparse.ambient_subset A) hh (by rwa [stable_ambient_card]) D a ha hd
  rw [shift,full S] at hv
  exact hv

end LogRank.JointPick
