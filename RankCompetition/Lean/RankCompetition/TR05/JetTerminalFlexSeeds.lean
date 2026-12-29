module

public import RankCompetition.TR05.JetTerminalNetHidden
public import RankCompetition.TR05.JetTerminalPlain
public import RankCompetition.TR05.JetTerminalNetTall

/-!
Preserve the common high-coordinate readings for both kinds of terminal projection.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Terminal.Net

open Circuit Hidden

theorem moved {a b N u k L s : ℕ} (ha : 0 < a) (hb : 0 < b) (hks : k ≤ s) (hs : s < a)
    (hl : L ≤ b) (hN : N = (a-s)+u) (hu : 0 < u) (huk : u < k) (hka : k ≤ a-s ∨ N ≤ L)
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
  rcases hka with hka | hka
  · exact hidden ha hb hks hs hl hN hu huk hka hroom
  obtain ⟨d,G,r,hi,hd,hr,hread⟩ := tallRead hu huk (by omega : u < N) hka
  obtain ⟨f,hf,hlt,hlast,hgap⟩ := vacancies hN hu d hi hd
  have hz : ∃ t, f t = 0 := by
    by_contra! hn
    let F : Fin (a-s) ⊕ Fin (u-1) → Fin (N-2) := Sum.elim
      (fun i => ⟨f i-1,by have := hlt i; have := hlast i; have := hn i; omega⟩)
      (fun l => ⟨N-2-d l,by have := hd l; omega⟩)
    have inj : Function.Injective F := by
      rintro (i | l) (j | m) e <;> have he := congrArg Fin.val e <;> dsimp [F] at he
      · exact congrArg Sum.inl (hf (by have := hn i; have := hn j; omega))
      · have := hn i
        have := hd m
        have := hgap m i
        omega
      · have := hn j
        have := hd l
        have := hgap l j
        omega
      · exact congrArg Sum.inr (hi (by have := hd l; have := hd m; omega))
    have := Fintype.card_le_of_injective F inj
    simp only [Fintype.card_sum,Fintype.card_fin] at this
    omega
  obtain ⟨t,ht⟩ := hz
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

theorem flatSeed {a b k L s N : ℕ} (ha : 0 < a) (hb : 0 < b) (hks : k ≤ s)
    (hs : s < a) (hl : L ≤ b) (hN : N = a-s) (hroom : N ≤ k*L) :
    ∃ (z : Seed (Fin a) (Fin b)) (o : Fin a),
      s ≤ o.val ∧ (∀ p < N, upto (dx z) p o = if p=0 then 1 else 0) ∧
      (∀ x : Fin a, s ≤ x.val → ∃ p < N, ∀ y : Fin a, s ≤ y.val →
        upto (dx z) p y = basisPoint x y) ∧
      LinearIndependent ℝ (fun p : Fin N => fun v : Fin k × Fin L =>
        line z p.val (early ha 0 v.1.val,early hb 0 v.2.val)) := by
  have hk : 0 < k := by
    by_contra! h
    rw [show k = 0 by omega,zero_mul] at hroom
    omega
  obtain ⟨w,hw⟩ := plain ha hb hk (hks.trans hs.le) hl hroom
  let f : Fin (a-s) → ℕ := Fin.val
  let t := witness b N f (0 : ℕ → Fin k → ℝ) (0 : Fin L → ℕ)
  let z : Seed (Fin a) (Fin b) :=
    ((fun x => if s ≤ x.val then t.1.1 x else w.1.1 x,w.1.2),w.2)
  have he (x : Fin a) (hx : s ≤ x.val) (p : ℕ) (hp : p < N) :
      upto (dx z) p x = Hidden.mark f p x := by
    have eq : upto (dx z) p x = upto (dx t) p x := by
      simp only [upto,before,Finset.sum_apply,dx,z,ite_eq_left hx]
    exact eq.trans (high _ _ _ hks x hx hp)
  let o : Fin a := ⟨s,hs⟩
  have ho : s ≤ o.val := le_rfl
  refine ⟨z,o,ho,?_,?_,?_⟩
  · intro p hp
    rw [he o ho p hp,Hidden.mark,dite_eq_left ho]
    simp [f,offset,o,eq_comm]
  · intro x hx
    have hp : f (offset x hx) < N := by rw [hN]; exact (offset x hx).isLt
    refine ⟨_,hp,fun y hy => ?_⟩
    rw [he y hy _ hp]
    exact mark_basis (f:=f) Fin.val_injective x hx y hy
  · convert hw using 1
    funext p v
    have hv : (early ha 0 v.1.val).val < s := by
      simp only [early,zero_add,Nat.mod_eq_of_lt (v.1.isLt.trans_le (hks.trans hs.le))]
      exact v.1.isLt.trans_le hks
    simp only [line,term,z,ite_eq_right hv.not_ge]

end RankCompetition.TR05.Jet.Terminal.Net
