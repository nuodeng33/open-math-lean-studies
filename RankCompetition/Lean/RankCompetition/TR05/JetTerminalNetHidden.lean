module

public import RankCompetition.TR05.JetTerminalHidden

/-!
Keep one common reading of the constant coefficient among the high coordinates.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Terminal.Net

open Circuit Hidden

private theorem with_zero {a s N u : ℕ} (hs : s < a)
    (hN : N = (a-s)+u) (hu : 0 < u) (d : Fin (u-1) → ℕ)
    (hi : Function.Injective d) (hd : ∀ i, 1 ≤ d i ∧ d i+1 < N) :
    ∃ (f : Fin (a-s) → ℕ) (t : Fin (a-s)), Function.Injective f ∧ f t = 0 ∧
      (∀ x, f x < N) ∧ (∀ x, f x ≠ N-1) ∧ (∀ l x, f x ≠ N-1-d l) := by
  obtain ⟨f,hf,hlt,hlast,hgap⟩ := vacancies hN hu d hi hd
  by_cases hz : ∃ t, f t = 0
  · obtain ⟨t,ht⟩ := hz
    exact ⟨f,t,hf,ht,hlt,hlast,hgap⟩
  let t : Fin (a-s) := ⟨0,by omega⟩
  let g (i : Fin (a-s)) := if i=t then 0 else f i
  have hp (x : Fin (a-s)) : f x ≠ 0 := fun e => hz ⟨x,e⟩
  refine ⟨g,t,?_,by simp [g],?_,?_,?_⟩
  · intro i j h
    unfold g at h
    split_ifs at h with hi' hj'
    · exact hi'.trans hj'.symm
    · exact False.elim (hp j h.symm)
    · exact False.elim (hp i h)
    · exact hf h
  · intro x
    unfold g
    split
    · omega
    · exact hlt x
  · intro x
    unfold g
    split
    · omega
    · exact hlast x
  intro l x
  unfold g
  split
  · have := hd l
    omega
  · exact hgap l x

theorem hidden {a b N u k L s : ℕ} (ha : 0 < a) (hb : 0 < b) (hks : k ≤ s) (hs : s < a)
    (hl : L ≤ b) (hN : N = (a-s)+u) (hu : 0 < u) (huk : u < k) (hka : k ≤ a-s)
    (hroom : N*u+1 ≤ k*L) :
    ∃ (z : Seed (Fin a) (Fin b)) (d : Fin (u-1) → ℕ) (o : Fin a),
      (∀ i, 1 ≤ d i ∧ d i+1 < N) ∧
      (∀ x : Fin a, s ≤ x.val → upto (dx z) (N-1) x = 0) ∧
      (∀ l, ∀ x : Fin a, s ≤ x.val → upto (dx z) (N-1-d l) x = 0) ∧
      s ≤ o.val ∧ (∀ p < N, upto (dx z) p o = if p=0 then 1 else 0) ∧
      (∀ x : Fin a, s ≤ x.val → ∃ p < N, ∀ y : Fin a, s ≤ y.val →
        upto (dx z) p y = basisPoint x y) ∧
      LinearIndependent ℝ (fun l : Index N u => fun v : Fin k × Fin L =>
        piece z N d l (early ha 0 v.1.val,early hb 0 v.2.val)) := by
  obtain ⟨d,G,r,hi,hd,hr,hread⟩ := canRead N u k L hu huk (by omega) hroom
  obtain ⟨f,t,hf,ht,hlt,hlast,hgap⟩ := with_zero hs hN hu d hi hd
  let o : Fin a := ⟨s+t.val,by omega⟩
  have ho : s ≤ o.val := by dsimp [o]; omega
  have he : offset o ho = t := Fin.ext (by dsimp [o,offset]; omega)
  refine ⟨witness b N f G r,d,o,hd,?_,?_,ho,?_,?_,?_⟩
  · intro x hx
    rw [high _ _ _ hks x hx (by omega)]
    exact mark_zero hlast x hx
  · intro l x hx
    rw [high _ _ _ hks x hx (by omega)]
    exact mark_zero (hgap l) x hx
  · intro p hp
    rw [high _ _ _ hks o ho hp,Hidden.mark,dite_eq_left ho,he,ht]
    simp only [eq_comm]
  · intro x hx
    refine ⟨f (offset x hx), hlt _, fun y hy => ?_⟩
    rw [high _ _ _ hks y hy (hlt _)]
    exact mark_basis hf x hx y hy
  · have hz := low (N:=N) f G r ha hb (hks.trans hs.le) hl
    have he' : (fun l : Index N u => fun v : Fin k × Fin L =>
        piece (witness b N f G r) N d l (early ha 0 v.1.val,early hb 0 v.2.val)) =
        observed (N:=N) (u:=u) d G r := by
      funext l v
      exact measure (by omega) hd hr hz l v
    rwa [he']

end RankCompetition.TR05.Jet.Terminal.Net
