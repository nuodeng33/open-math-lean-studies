module

public import ShiftProfiles.Trim

@[expose] public section
namespace MultiplicationBudget.ShiftProfiles
open Polynomial CutRanks Variations
noncomputable section

open Module Submodule Variations.Route

variable {K : Type} [Field K] [CharZero K] {A B I C : Finset ℕ}
  {n t k M L R N b r : ℕ} {P : Route K} {X W : Space K} {v : ℝ}
  {x : ℕ → K[X]} {Γ : ℕ → Finset K}

/-- For the first pair of blocks, the shifted dimension itself bounds
the number of anchors. No generic maximal independent family is needed. -/
theorem first_expand (s : P.Selected X W n k N M r A x Γ)
    (h : P.Valid b n) (pn : 0 < N) (wide : Wide r (4*N) X v)
    (lim : Limited r N (P.V k)) (hw : W ≤ P.V k)
    (size : (t:ℝ)*(2*r+1) ≤ v) : Long r W t := by
  obtain ⟨B,sel⟩ := anchors r (M+r) x A
  have gained := lift_to (zero_long r (W ⊓ X)) s.start (fun i hi => (s.rows i hi).lift) sel
  obtain ⟨i,hit,no,S,loss,fix,curr⟩ := s.afford h pn sel (s.upper hw lim sel)
  obtain ⟨q,nq,hq,eq⟩ := sel.rejection i hit no
  have hi := (s.good i hit).1
  have low := wide (X ⊓ P.second S i) inf_le_left (h.intersection hi (s.old i hit) loss)
  have big : M+2*r < (q*P.f i).natDegree := by
    rw [natDegree_mul nq (nonvanishing h hi)]
    exact (s.height i hit).trans_le (Nat.le_add_left ..)
  have upper : width (X ⊓ P.second S i) r ≤ (B.card+1)*(2*r+1) := by
    have rank := isolated ((collect_bound x (insert i B)).mul (low_bound K (2*r))) big
      (shifted_inclusion (S := X ⊓ P.second S i)
        (fun p hp => s.derivative sel.sub fix hit curr hq eq hp.2))
    rw [Finset.card_insert_of_notMem no] at rank
    exact rank
  have strict : t*(2*r+1) < width (X ⊓ P.second S i) r := by
    unfold score at low
    have lt : (t:ℝ)*(2*r+1) < width (X ⊓ P.second S i) r := by linarith
    exact_mod_cast lt
  apply gained.shorten
  have := lt_of_mul_lt_mul_right (strict.trans_le upper) (Nat.zero_le _)
  omega

theorem first_pair (ready : P.Ready n N L I)
    (h : P.Valid b n) (hk : k ≤ n) (pn : 0 < N)
    (lim : Limited r N (P.V k)) (wide : Wide r (4*N) X v)
    (hx : X ≤ low K M) (gap : M+2*r < L) (old : ∀ i ∈ I, X ≤ P.V i)
    (cut : ∀ i ∈ I, i < k) (sub : X ≤ P.V k) (size : 18*N ≤ I.card)
    (goal : (t:ℝ)*(2*r+1) ≤ v) :
    ∃ J M' L' Y, J ⊆ I ∧ J.card+18*N=I.card ∧ P.Ready n N L' J ∧
      Y ≤ P.V k ∧ Y ≤ low K M' ∧ M'+2*r < L' ∧ (∀ i ∈ J, Y ≤ P.V i) ∧
      Robust r N Y t := by
  obtain ⟨A,C,m₁,l₁,ac,cc,early,csize,first,le,gap₁,ready'⟩ :=
    ready.extract h pn gap (by omega)
  obtain ⟨B,J,m₂,l₂,bs,js,order,jsize,second,le',gap₂,rest⟩ :=
    ready'.extract h pn gap₁ (by omega)
  have inc : A ∪ B ⊆ I := Finset.union_subset ac (bs.trans cc)
  have hs := h.join_le hk sub (fun i hi => cut i (inc hi))
  refine ⟨J,m₂,l₂,P.joinBatches X A B,js.trans cc,by omega,rest,hs,
    join_small first second le le' hx,gap₂,?_,?_⟩
  · intro i hi
    have ii := cc (js hi)
    apply h.join_le ((cut _ ii).trans_le hk).le (old _ ii)
    intro j hj
    exact (Finset.mem_union.mp hj).elim (fun l => early _ l _ (js hi)) (fun p => order _ p _ hi)
  intro W hw loss
  obtain ⟨D,y,x,Γ,s⟩ := choose_pair h first second (early.mono le_rfl bs) le hx
    (fun _ hi => old _ (inc hi)) (fun _ hi => cut _ (inc hi)) hw loss
  exact first_expand s h pn wide lim (hw.trans hs) goal

end
end MultiplicationBudget.ShiftProfiles
