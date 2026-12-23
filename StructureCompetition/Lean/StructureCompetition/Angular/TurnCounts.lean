module

public import StructureCompetition.Angular.PhaseOrder

/-! Counting positive and negative turns with multiplicity gives strict displacement bounds on every short arc. -/

@[expose] public section

namespace StructureCompetition.Angular
open Filter Topology Set
noncomputable section

open Real

def productLift (W : Multiset ℂ) (t : ℝ) := (W.map (fun a => linearPhase a t)).sum

structure TurnCounts (d p q : ℕ) (φ : ℝ → ℝ) : Prop where
  total : p+q=d
  half : ∀ t, φ (t+π)=φ t+((p:ℝ)-q)*π
  lower : ∀ s t, s<t → t<s+π → -(q:ℝ)*π≤φ t-φ s
  upper : ∀ s t, s<t → t<s+π → φ t-φ s≤p*π
  strict : 0<d → ∀ s t, s<t → t<s+π → φ t-φ s∈Ioo (-(q:ℝ)*π) (p*π)

variable {W : Multiset ℂ} {p q d : ℕ} {φ : ℝ → ℝ}

theorem TurnCounts.plus (h : TurnCounts d p q φ) {a : ℂ} (ha : a.im≠0)
    (he : orientation a=1) :
    TurnCounts (d+1) (p+1) q (fun t => linearPhase a t+φ t) := by
  have hs (s t) (x : s<t) (y : t<s+π) :
      linearPhase a t+φ t-(linearPhase a s+φ s)∈Ioo (-(q:ℝ)*π) (((p+1:ℕ):ℝ)*π) := by
    have hv := (linear_movement ha x y).resolve_right (fun hp => by
      rw [he] at hp;norm_num at hp)
    rw [Nat.cast_add,Nat.cast_one]
    exact ⟨by linarith only [h.lower s t x y,hv.2.1],by linarith only [h.upper s t x y,hv.2.2]⟩
  refine ⟨by have := h.total;omega,?_,fun s t x y => (hs s t x y).1.le,
    fun s t x y => (hs s t x y).2.le,fun _ => hs⟩
  intro t
  rw [linear_half,h.half,he,Int.cast_one,Nat.cast_add,Nat.cast_one]
  ring

theorem TurnCounts.minus (h : TurnCounts d p q φ) {a : ℂ} (ha : a.im≠0)
    (he : orientation a= -1) :
    TurnCounts (d+1) p (q+1) (fun t => linearPhase a t+φ t) := by
  have hs (s t) (x : s<t) (y : t<s+π) :
      linearPhase a t+φ t-(linearPhase a s+φ s)∈Ioo (-((q+1:ℕ):ℝ)*π) (p*π) := by
    have hv := (linear_movement ha x y).resolve_left (fun hp => by
      rw [he] at hp;norm_num at hp)
    rw [Nat.cast_add,Nat.cast_one]
    exact ⟨by linarith only [h.lower s t x y,hv.2.1],by linarith only [h.upper s t x y,hv.2.2]⟩
  refine ⟨by have := h.total;omega,?_,fun s t x y => (hs s t x y).1.le,
    fun s t x y => (hs s t x y).2.le,fun _ => hs⟩
  intro t
  rw [linear_half,h.half,he,Int.cast_neg,Int.cast_one,Nat.cast_add,Nat.cast_one]
  ring

theorem product_counts (hw : ∀ a∈W, a.im≠0) : ∃ p q, TurnCounts W.card p q (productLift W) := by
  induction W using Multiset.induction_on with
  | empty =>
    exact ⟨0,0,by constructor <;> simp [productLift]⟩
  | @cons a W ih =>
    have ha := hw a (Multiset.mem_cons_self _ _)
    obtain ⟨p,q,h⟩ := ih (fun b hb => hw b (Multiset.mem_cons_of_mem hb))
    rw [Multiset.card_cons,show productLift (a ::ₘ W)=
      fun t => linearPhase a t+productLift W t by funext t;simp [productLift]]
    rcases orientation_sign a with he|he
    · exact ⟨_,_,h.plus ha he⟩
    exact ⟨_,_,h.minus ha he⟩

end
end StructureCompetition.Angular
