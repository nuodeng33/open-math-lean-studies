module

public import RankCompetition.TR05.JetDuoView

/-!
Reading both portions of a source on consecutive coordinate intervals.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

namespace Duo
open RankCompetition.TR05.Group Polynomial Circuit
variable {I A B : Type} {s d r a b : ℕ}

def skip (x : ℕ → A) (p : ℕ) (k : ℕ) := x (p+k)

theorem skip_distinct {x : ℕ → A} {p l : ℕ} (h : Distinct x (p+l)) :
    Distinct (skip x p) l := by
  intro i hi j hj he
  have := h (p+i) (by omega) (p+j) (by omega) he
  omega

theorem skip_inside {x : ℕ → A} {p l : ℕ} {u : A} (h : band (skip x p) l u) :
    band x (p+l) u := by
  obtain ⟨i,hi,he⟩ := h
  exact ⟨p+i,by omega,he⟩

theorem head_inside {x : ℕ → A} {p l : ℕ} {u : A} (h : band x p u) :
    band x (p+l) u := by
  obtain ⟨i,hi,he⟩ := h
  exact ⟨i,by omega,he⟩

theorem skip_off {x : ℕ → A} {p l : ℕ} {u : A} (h : Distinct x (p+l))
    (h₁ : band x p u) (h₂ : band (skip x p) l u) : False := by
  obtain ⟨i,hi,rfl⟩ := h₁
  obtain ⟨j,hj,he⟩ := h₂
  have := h (p+j) (by omega) i (by omega) he
  omega


namespace Data

variable {D : Data I} {j i : I} {W : Space A B} {z : Key I → Seed A B}
  {x : ℕ → A} {y : ℕ → B} (h : D.View z j W)


structure Chosen (D : Data I) (z : Key I → Seed A B) (i : I) (x : ℕ → A) (y : ℕ → B) : Prop where
  left : z (P i) = sample x y (D.p i)
  right : z (Q i) = sample (skip x (D.p i)) (skip y (D.p i)) (D.l i)

include h

theorem View.ownX (hz : D.Chosen z j x y) (k : ℕ) (hk : k < D.size j) (b : B) :
    unitCell (x k) b ∈ W := by
  rw [← at_cell]
  by_cases he : k < D.p j
  · rw [← read_x x y he,← hz.left]
    exact h.selfX (P j) rfl _ he _
  have hu : k-D.p j < D.l j := by unfold size at hk;omega
  have ha : x k = skip x (D.p j) (k-D.p j) := by unfold skip;rw [Nat.add_sub_of_le (by omega)]
  rw [ha,← read_x _ (skip y (D.p j)) hu,← hz.right]
  exact h.selfX (Q j) rfl _ hu _

theorem View.ownY (hz : D.Chosen z j x y) (k : ℕ) (hk : k < D.size j) (a : A) :
    unitCell a (y k) ∈ W := by
  rw [← at_cell]
  by_cases he : k < D.p j
  · rw [← read_y x y he,← hz.left]
    exact h.selfY (P j) rfl _ he _
  have hu : k-D.p j < D.l j := by unfold size at hk;omega
  have ha : y k = skip y (D.p j) (k-D.p j) := by unfold skip;rw [Nat.add_sub_of_le (by omega)]
  rw [ha,← read_y (skip x (D.p j)) _ hu,← hz.right]
  exact h.selfY (Q j) rfl _ hu _

theorem View.outgoing (hz : D.Chosen z i x y) (hj : D.f i = j)
    (k : ℕ) (hk : k < D.p i) (l : ℕ) (hl : l < D.l i) :
    unitCell (x k) (skip y (D.p i) l) ∈ W ∧ unitCell (skip x (D.p i) l) (y k) ∈ W := by
  have hu := h.pq i hj k hk l hl
  have hv := h.qp i hj l hl k hk
  rw [hz.left,hz.right,read_x _ _ hk,read_y _ _ hl,at_cell] at hu
  rw [hz.left,hz.right,read_x _ _ hl,read_y _ _ hk,at_cell] at hv
  exact ⟨hu,hv⟩

end Data

end Duo

end RankCompetition.TR05.Jet
