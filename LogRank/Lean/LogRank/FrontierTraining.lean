module

public import LogRank.EvasiveMax
public import LogRank.EvasiveSample
public import LogRank.RamseyCount

/-! Guessing an unordered set of pivot positions only costs one bit per observation. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Frontier

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Sample
variable {a j s u v N L D : ℕ}


variable {M : Matrix X Y ℝ}

theorem leave_equiv (e e' : Fin n ↪ Fin a) (h : train e = train e')
    {x : Fin a → X} (hx : ∀ i, M.row (x (e i)) ∈ learned M e x) :
    ∀ i, M.row (x (e' i)) ∈ learned M e' x := by
  intro i
  have hh : e' i ∈ Set.range e := by
    by_contra hn
    have ht := (train_iff e (e' i)).mpr hn
    rw [h,train_iff] at ht
    exact ht (Set.mem_range_self _)
  obtain ⟨l,hl⟩ := hh
  rw [← hl]
  have heq : learned M e x = learned M e' x := by unfold learned; rw [h]
  exact heq ▸ hx l

theorem positions [Finite Y] {S : Finset (Fin a → X)} (hs : S.Nonempty)
    (hr : ∀ x ∈ S, (M.submatrix x id).rank+n ≤ a) :
    ∃ (e : Fin n ↪ Fin a), ∃ T ⊆ S, S.card ≤ 2^a*T.card ∧
      ∀ x ∈ T, ∀ i, M.row (x (e i)) ∈ learned M e x := by
  obtain ⟨A,T,hT,hc,h⟩ := fix_code S hs
    (fun A : Finset (Fin a) => fun x => ∃ e : Fin n ↪ Fin a,
      train e = A ∧ ∀ i, M.row (x (e i)) ∈ learned M e x) (by
        intro x hx
        obtain ⟨e,he⟩ := learned_drop M x (hr x hx)
        exact ⟨_,e,rfl,he⟩)
  obtain ⟨x,hx⟩ := card_pos.mp (Nat.pos_of_mul_pos_left (hs.card_pos.trans_le hc))
  obtain ⟨e,he,_⟩ := h x hx
  rw [Fintype.card_finset,Fintype.card_fin] at hc
  refine ⟨e,T,hT,hc,fun z hz => ?_⟩
  obtain ⟨e',he',hh⟩ := h z hz
  exact leave_equiv e' e (he'.trans he.symm) hh

end LogRank.Frontier
