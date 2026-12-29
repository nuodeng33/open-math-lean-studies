module

public import LogRank.ErasureTraces

/-! First test the rank on all columns. Only then fix the rows on which to count completely observed patterns. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Erasure

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Greedy
variable {z a s j : ℕ} {f : X → Y → Bool}

variable [Fintype X] [Fintype Y]

omit [Fintype X] in
theorem same_col (h : ∀ i y y', f i y = f i y') : (bitMatrix f).rank ≤ 1 := by
  cases isEmpty_or_nonempty Y with
  | inl he => exact (rank_le_card_width _).trans (by simp)
  | inr he =>
    let a : Unit → Y := fun _ => Classical.choice he
    have ht : ((bitMatrix f).submatrix id a).submatrix id (fun _ : Y => ()) = bitMatrix f := by
      ext i y
      simp only [Matrix.submatrix_apply,id_eq,bitMatrix_apply,h i (a ()) y]
    rw [← ht]
    exact (rank_submatrix_le _ _ _).trans ((rank_le_card_width _).trans (by simp))

open SignTest

variable {S : Finset X} {T : Finset Y} {E : Matrix ↥S ↥T ℝ}

theorem clean_side (hS : S.Nonempty) (hT : T.Nonempty)
    (hr : 2 ≤ r) (hf : (bitMatrix f).rank ≤ r) (hb : 4*b ≤ r)
    (he : r*nnz E ≤ b*(S.card*T.card)) (hp : Few (block f S T) E r z) :
    OnSide f r 1 S ∨ OnSide (Function.swap f) r (4*b+z) T := by
  let _ := hS.to_subtype
  let _ := hT.to_subtype
  let k := (r+1)/2+1
  let M := (bitMatrix f).submatrix (Subtype.val : ↥S → X) id
  apply or_iff_not_imp_left.mpr
  intro hno
  have h (A : Finset ↥S) (ha : Fintype.card ↥S ≤ 2*A.card) : k ≤ rrank M A := by
    by_contra! hn
    apply hno
    refine ⟨ambient A,Sparse.ambient_subset A,by simpa using ha,?_⟩
    let u (x : ↥(ambient A)) : ↥A :=
      ⟨(mem_ambient.mp x.property).choose,(mem_ambient.mp x.property).choose_spec.1⟩
    have hv (x : ↥(ambient A)) : (u x).val.val = x.val := (mem_ambient.mp x.property).choose_spec.2
    have hi := rank_pullInputs (strip (strip f S) A) u id
    simp only [strip,id_eq,hv] at hi
    exact hi.trans (show rrank M A ≤ (r+1)/2 by unfold k at hn; omega)
  obtain ⟨I,V,hi,hv,hzero⟩ := clean M E h (by omega : 0 < r) (by unfold k; omega)
    hb (by rw [Fintype.card_coe,Fintype.card_coe]; exact he)
  have hc : (bitMatrix (strip (block f S T) I)).rank ≤ r :=
    (rank_pullInputs f (fun i : I => i.val.val) (Subtype.val : ↥T → Y)).trans hf
  obtain ⟨W,_,hw,hc'⟩ := hp.classify hc hzero
  have hlow : (bitMatrix (block f (ambient I) (ambient W))).rank ≤ 1 := by
    apply le_trans (Sparse.ambient_rank (bitMatrix f) I W)
    exact same_col (f := block (block f S T) I W)
      fun i y y' => hc' _ i.property _ y.property _ y'.property
  refine ⟨ambient W,Sparse.ambient_subset W,?_,?_⟩
  · rw [pow_add,mul_assoc,stable_ambient_card]
    rw [Fintype.card_coe] at hv
    exact hv.trans (Nat.mul_le_mul_left _ hw)
  have hh := (thin_of_rank_block (f := f) (ambient I) (ambient W) hlow).resolve_left
    (fun hn => by
      have hx' : k ≤ ((bitMatrix f).rank+1)/2 :=
        (hi.trans (ambient_rrank (bitMatrix f) I)).trans hn
      unfold k at hx'
      omega)
  exact hh.mono (Nat.div_le_div_right (Nat.add_le_add_right hf _))

end LogRank.Erasure
