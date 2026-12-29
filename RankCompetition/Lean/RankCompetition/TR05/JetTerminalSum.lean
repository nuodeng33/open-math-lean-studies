module

public import RankCompetition.TR05.JetTerminalLocal
public import RankCompetition.TR05.JetTerminalCosts
public import RankCompetition.TR05.JetTerminalDeliver
public import RankCompetition.TR05.JetTerminalTest

/-!
The first sweep is onto in every row. The second sweep adds its kernel at the final receiver.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

namespace Terminal
open Circuit Polynomial RankCompetition.TR05.Group
variable {I A B : Type} {N u k L a b d r : ℕ}
namespace Cycle

variable [Fintype I] {D : Cycle I} (H : D.Valid a b r)
include H

theorem Valid.local_trial (hab : a≤b) (i : I) :
    ∃ z : I → Seed (Fin a) (Fin b), front (D.test a i z) = ⊤ ∧
      finrank ℝ (Aux (Fin a) (D.n i)) + D.bill a b i ≤ finrank ℝ (D.test a i z) := by
  have hs := H.small (D.f i)
  have hl := H.lower i
  have hd : a≤D.n (D.f i)+D.n (D.last i) := H.lower (D.f i)
  have h₁ : D.n (D.f i) + D.n (D.last i) ≤ b := H.upper (D.f i)
  have h₂ : D.room b i+D.n (D.f i)+D.n (D.last i)=b := by unfold room;omega
  have h₃ : D.n i=a-D.n (D.f i)+D.excess a i := by unfold excess;omega
  obtain ⟨x,y,w,hx⟩ := one_trial (by omega : 0<a) (by omega : 0<b) (H.pos (D.f i))
    hs (H.small (D.last i)) h₂ (rfl : D.excess a (D.f i) = D.n (D.f i)-(a-D.n (D.last i)))
    hd h₃ (rfl : D.width a i = min _ _) (H.plain i) (H.moved i)
  obtain ⟨z,hi,hf,hj⟩ := H.assign i x y w
  refine ⟨z,?_⟩
  rw [test,hi,hf,hj]
  exact hx

omit H in
def Streams (D : Cycle I) (z : I → Seed A B) (W : ℝ → Bands I A B) : Prop :=
  ∀ i, Carries W i (D.f i) (D.last i) (D.n i) (z i)

variable {z : I → Seed A B} {W : ℝ → Bands I A B} (h : D.Streams z W)
include h

theorem Streams.next (i : I) :
    Carries W (D.f i) (D.last i) i (D.n (D.f i)) (z (D.f i)) := by
  have ht := h (D.f i)
  rw [show D.last (D.f i)=i from H.loop i] at ht
  exact ht

theorem Streams.endRow (i : I) :
    Carries W (D.last i) i (D.f i) (D.n (D.last i)) (z (D.last i)) := by
  have ht := h (D.last i)
  rw [show D.last (D.last i)=D.f i from congrArg D.f (H.loop i),H.loop] at ht
  exact ht

theorem Streams.finish (hf : ∀ i, front (D.test a i z) = ⊤) (i : I) :
    back (D.test a i z) ≤ shown W (D.last i) := by
  apply lastPass (h i) (h.next H i) (h.endRow H i)
  intro hv p hp x
  exact firstPass (h (D.f i)) (h.next H (D.f i)) (h.endRow H (D.f i)) (hf (D.f i)) hv p hp x

theorem Streams.rank [Fintype A] [Fintype B] (hab : a≤b)
    (hz : ∀ i, front (D.test a i z) = ⊤ ∧ finrank ℝ (Aux A (D.n i)) + D.bill a b i ≤
      finrank ℝ (D.test a i z)) :
    r*(a+b)+Fintype.card I ≤ finrank ℝ (special W) := by
  have hf (i) : front (D.test a i z) = ⊤ := (hz i).1
  have hj : ∑ j, finrank ℝ (shown W j) ≤ finrank ℝ (special W) :=
    separate_rows (shown W) _ (fun _ => le_rfl)
  rw [← Equiv.sum_comp (D.f.trans D.f) (fun j => finrank ℝ (shown W j))] at hj
  rw [← H.total hab]
  refine le_trans (sum_le_sum (fun i _ => ?_)) hj
  have ht := (hz i).2
  rw [balance,hf i,finrank_top] at ht
  exact (Nat.le_of_add_le_add_left ht).trans (Submodule.finrank_mono (h.finish H hf i))

end Cycle

end Terminal

end RankCompetition.TR05.Jet
