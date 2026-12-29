module

public import RankCompetition.TR05.JetTerminalNetSpace

/-!
Separate the private coordinates of all primary receivers before recovering their shared coordinate.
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
namespace Net
variable {T : Type} [DecidableEq T] [Fintype T] {M : Study T (Fin a) B N} {Q : T → Finset (Fin a)}
    {z : Seed (Fin a) B} {o : Fin a}

structure Marked (M : Study T (Fin a) B N) (Q : T → Finset (Fin a))
    (z : Seed (Fin a) B) (o : Fin a) : Prop where
  paid : Paid M Q
  privateSlot : ∀ t t' x, x ∈ Q t → x ∈ Q t' → x ≠ o → t=t'
  hit : ∀ t, ∀ x ∈ Q t, ∃ p<N, ∀ s, ∀ y ∈ Q s, upto (dx z) p y = basisPoint x y
  common : ∀ p<N, upto (dx z) p o = if p=0 then 1 else 0
  arrive : ∀ p<N, ∀ q : Fin N, (fun _ => stamp z p q) ∈ front M
  initial : ∀ s, ∀ p<N, pad s (list N z p) ∈ front M

variable (h : Marked M Q z o)
include h

theorem Marked.shift (s : T) (x : Fin a) (hx : x∈Q s) (q : Fin N) :
    (fun _ => unitCell x q) ∈ front M := by
  obtain ⟨p,hp,he⟩ := h.hit s x hx
  have hp' := h.paid.uniform (upto (dx z) p-basisPoint x)
    (fun t y hy => by rw [Pi.sub_apply,he _ _ hy,sub_self]) q
  have hb : (fun _ : T => stamp z p q) - (fun _ => unitCell x q) ∈ front M := by
    refine ⟨_,hp',?_⟩
    rw [← at_cell]
    funext t c
    change outer _ _ _ = _
    simp [stamp,outer,sub_mul]
  exact ((front M).sub_mem_iff_right (h.arrive _ hp q)).mp hb

theorem Marked.one (s : T) (x : Fin a) (hx : x ≠ o) (q : Fin N) :
    pad s (unitCell x q) ∈ front M := by
  by_cases ht : x∈Q s
  · have h₀ : ∑ t ∈ univ.erase s, pad t (unitCell x q) ∈ front M := by
      apply (front M).sum_mem
      intro t h₁
      have h₂ : x∉Q t := fun e => (mem_erase.mp h₁).1 (h.privateSlot t s x e ht hx)
      exact ⟨_,h.paid t x h₂ q,rfl⟩
    have hw := h.shift s x ht q
    rw [← pad_all (fun _ : T => unitCell x q),← add_sum_erase _ _ (mem_univ s)] at hw
    exact ((front M).add_mem_iff_left h₀).mp hw
  exact ⟨_,h.paid s x ht q,rfl⟩

theorem Marked.all (s : T) (x : Fin a) (q : Fin N) :
    pad s (unitCell x q) ∈ front M := by
  by_cases hx : x=o
  · subst x
    have hz (p : Fin N) : list N z q.val (o,p) = unitCell o q (o,p) := by
      by_cases hp : p.val≤q.val
      · simp only [list,ite_eq_left hp,h.common (q.val-p.val) (by omega),unitCell,Pi.single_apply,
          Prod.mk.injEq,true_and,Nat.sub_eq_zero_iff_le]
        split <;> split <;> first | rfl | omega
      simp [list,hp,unitCell,show p≠q by omega]
    have h₀ : pad s (list N z q.val-unitCell o q) ∈ front M := by
      apply stock_grid
      intro t p ht
      exact h.one s t (by rintro rfl; simp [hz] at ht) p
    rw [map_sub] at h₀
    exact ((front M).sub_mem_iff_right (h.initial s _ q.isLt)).mp h₀
  exact h.one s x hx q

theorem Marked.full : front M = ⊤ := by
  refine top_unique fun x _ => ?_
  rw [← pad_all x]
  exact (front M).sum_mem fun s _ => stock_grid M s (x s) fun u q _ => h.all s u q

end Net

end Terminal

end RankCompetition.TR05.Jet
