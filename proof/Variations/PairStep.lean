module

public import Variations.Expand

@[expose] public section
namespace MultiplicationBudget.Variations
open Polynomial CutRanks
noncomputable section

open Module Submodule

variable {K : Type} [Field K] [CharZero K] {A B I C : Finset ℕ}
  {n t k M L R N b r : ℕ} {P : Route K} {X W : Space K}

namespace Route

theorem robust_pair (h : P.Valid b n) (hk : k ≤ n) (pn : 0 < N)
    (lim : Limited r N (P.V k)) (robust : Robust r N X t)
    (block : P.Batch n N M L r A) (block' : P.Batch n N L R r B)
    (order : Before A B) (le : M ≤ L)
    (hx : X ≤ low K M) (old : ∀ i ∈ A ∪ B, X ≤ P.V i) (cut : ∀ i ∈ A ∪ B, i < k)
    (sub : P.joinBatches X A B ≤ P.V k) :
    Robust r N (P.joinBatches X A B) (grow t) := by
  intro W hw loss
  obtain ⟨D,y,x,Γ,s⟩ := choose_pair h block block' order le hx old cut hw loss
  have inc : X ≤ P.joinBatches X A B := le_sup_left
  have finite := ((history_bound (h.history hk)).mono sub).finite
  have he := codim_intersection finite inc hw loss
  rw [inf_comm] at he
  exact s.expansion h pn robust lim (hw.trans sub) (robust _ inf_le_right he)

omit [CharZero K] in
lemma Valid.join_le (h : P.Valid b n) (hk : k ≤ n) (old : X ≤ P.V k)
    (cut : ∀ i ∈ A ∪ B, i < k) : P.joinBatches X A B ≤ P.V k :=
  sup_le old (collected (fun i hi => h.product_mem (cut i hi) hk))

lemma join_small (block : P.Batch n N M L r A) (block' : P.Batch n N L R r B)
    (le : M ≤ L) (le' : L ≤ R) (hx : X ≤ low K M) :
    P.joinBatches X A B ≤ low K R := by
  refine sup_le (hx.trans (low_mono (le.trans le'))) (collected ?_)
  intro i hi
  apply mem_low.mpr
  rcases Finset.mem_union.mp hi with left|right
  · exact (block.cap i left).trans le'
  exact block'.cap i right

theorem Ready.two_blocks (ready : P.Ready n N L I)
    (h : P.Valid b n) (hk : k ≤ n) (pn : 0 < N)
    (lim : Limited r N (P.V k)) (robust : Robust r N X t)
    (hx : X ≤ low K M) (gap : M+2*r < L) (old : ∀ i ∈ I, X ≤ P.V i)
    (cut : ∀ i ∈ I, i < k) (sub : X ≤ P.V k) (size : 18*N ≤ I.card) :
    ∃ J M' L' Y, J ⊆ I ∧ J.card+18*N=I.card ∧ P.Ready n N L' J ∧
      Y ≤ P.V k ∧ Y ≤ low K M' ∧ M'+2*r < L' ∧ (∀ i ∈ J, Y ≤ P.V i) ∧
      Robust r N Y (grow t) := by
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
    exact (Finset.mem_union.mp hj).elim (fun l => early _ l _ (js hi)) (fun m => order _ m _ hi)
  exact robust_pair h hk pn lim robust first second (early.mono le_rfl bs) le hx
    (fun _ hi => old _ (inc hi)) (fun _ hi => cut _ (inc hi)) hs

end Route

end
end MultiplicationBudget.Variations
