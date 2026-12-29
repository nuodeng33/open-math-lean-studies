module

public import LogRank.EvasiveBoth

/-! Each color separately needs many rectangles, even when every rectangle may have rank up to half the ambient rank. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Evasive

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable {F : Fin m → Fin m → Bool} {g : ℕ}

theorem too_short (hp : Spread (commMatrix F) r 8 id)
    (hr : 2 ≤ r) (hq : 4*q ≤ 3*r) {A : Finset (Fin m)} (hl : Thin F q A) :
    A.card < r := by
  by_contra! hn
  have ht := hp.large (by omega : 0 < r) le_rfl hn
  change 8*r < 8*(bitMatrix (strip F A)).rank+r at ht
  unfold Thin at hl
  omega

theorem unused (hr : (d+1)*r ≤ m) (A : Fin d → Finset (Fin m))
    (ha : ∀ i, (A i).card ≤ r) :
    ∃ U : Finset (Fin m), r ≤ U.card ∧ ∀ x ∈ U, ∀ i, x ∉ A i := by
  refine ⟨(univ.biUnion A)ᶜ,?_,?_⟩
  · have hh := card_biUnion_le_card_mul univ A r (fun i _ => ha i)
    rw [card_univ,Fintype.card_fin] at hh
    rw [card_compl,Fintype.card_fin]
    rw [add_mul,one_mul] at hr
    omega
  intro x hx i hi
  exact mem_compl.mp hx (mem_biUnion.mpr ⟨i,mem_univ _,hi⟩)

theorem panels (hp : Both F r 8) (hr : (commMatrix F).rank = r) (hr' : 2 ≤ r)
    {a : Bool} (hk : 2*k ≤ r) (hd : (d+1)*r ≤ m) : ¬ Panels.Family F a d k := by
  intro hh
  obtain ⟨A,B,hA,hB,hf⟩ := hh.split
  have hq : 4*(((bitMatrix F).rank+k)/2) ≤ 3*r := by rw [matrix_eq] at hr;omega
  obtain ⟨U,hu,hu'⟩ := unused hd A (fun i => (too_short hp.1 hr' hq (hA i)).le)
  obtain ⟨V,hv,hv'⟩ := unused hd B (fun i => (too_short hp.2 hr' hq (hB i)).le)
  have hz (x : U) (y : V) : F x y = !a := by
    have ht : F x y ≠ a := by
      intro h
      rcases hf x y h with ⟨i,hi⟩|⟨i,hi⟩
      · exact hu' x x.property i hi
      exact hv' y y.property i hi
    cases a <;> cases he : F x y <;> simp [he] at ht ⊢
  have hl : (commMatrix (Subtable.cut F U V)).rank ≤ 1 :=
    (bit_block_rank (f := F) (Subtype.val : U → _) (Subtype.val : V → _) hz).trans
      (by cases a <;> decide)
  have ht := cross (f := F) (a := id) (e := id) (g := 8) hr ⟨hp.1,hr⟩
    ⟨hp.2,(swap_rank F).trans hr⟩ (by omega : 0 < r) le_rfl hu hv
  change 8*r < 8*(commMatrix (Subtable.cut F U V)).rank+r+r at ht
  omega

end LogRank.Evasive
