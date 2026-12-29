module

public import LogRank.ProductRateObstruct

/-! An exact sign twist by one product of two Gram matrices suffices on the whole original input. No dimension cap is placed on the twisted factorization. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ProductRate

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Real JointPick PairLaw PairEstimate
variable {a b c e p θ δ t μ : ℝ}

set_option exponentiation.threshold 2000

open PairBand PairCut PairBlock
variable [Fintype X] [Fintype Y] [Fintype Z] [Fintype I]
  {f : X → Y → Bool} {w : Bool}
  {z u E : Matrix Y Z ℝ} {v l D : Matrix X I ℝ}

omit [Fintype X] [Fintype Y] in
theorem Cheap.restrict {A B : Type} (h : Cheap f k) (u : A → X) (v : B → Y) :
    Cheap (fun i y => f (u i) (v y)) k := by
  obtain ⟨Z,I,_,_,l,z,hl,hz,hr',hr,hh⟩ := h
  exact ⟨Z,I,inferInstance,inferInstance,l.submatrix u id,z.submatrix v id,
    fun i => hl (u i),fun j => hz (v j),
    (rank_submatrix_le _ _ _).trans hr',(rank_submatrix_le _ _ _).trans hr,pull hh u v⟩

theorem protocol (hk : 64 ≤ k) (hr : (commMatrix f).rank ≤ r) (hh : height r ≤ k)
    (h : Cheap f k) : detCommComplexity f ≤ 20*k^1411 := by
  have hg : r ≤ 2^k :=
    (lt_two_height r).le.trans (Nat.pow_le_pow_right (by decide) hh)
  apply le_trans _ (JointPick.price_le hk hh)
  by_contra! hd
  obtain ⟨A,B,_,_,_,_,l,v,ht,_⟩ := JointPick.adversary hk hr hg hd
  exact excludes hk ht (h.restrict l v)

def Patch (f : X → Y → Bool) (k q : ℕ) : Prop :=
  ∃ (S : Finset X) (T : Finset Y), Fintype.card X ≤ 2^q*S.card ∧
    Fintype.card Y ≤ 2^q*T.card ∧ Cheap (block f S T) k

theorem persist (hk : 64 ≤ k) (hr : (commMatrix f).rank ≤ r) (hh : height r ≤ k)
    (hd : Cascade.price r (q+(8*k^1410+3)) 0 < detCommComplexity f) :
    ∃ (A B : Type) (_ : Fintype A) (_ : Fintype B) (_ : Nonempty A) (_ : Nonempty B)
      (l : A ↪ X) (v : B ↪ Y), ¬ Patch (fun i y => f (l i) (v y)) k q := by
  have hg : r ≤ 2^k :=
    (lt_two_height r).le.trans (Nat.pow_le_pow_right (by decide) hh)
  have he : r ≤ (r+1)*4^0+1 := by simp; omega
  obtain ⟨I,J,_,_,l,e,s,m,S,T,_,hm,hc⟩ := Cascade.witness hr he hd
  let _ := hc.left.nonempty.to_subtype
  let _ := hc.right.nonempty.to_subtype
  have hx := Cascade.uniform hc (Nat.succ_pos r) hm
  let u : ↥S ↪ X := (Function.Embedding.subtype (fun i => i ∈ S)).trans l
  let v : ↥T ↪ Y := (Function.Embedding.subtype (fun i => i ∈ T)).trans e
  refine ⟨↥S,↥T,inferInstance,inferInstance,inferInstance,inferInstance,u,v,?_⟩
  rintro ⟨U,V,hU,hV,ht⟩
  rw [Fintype.card_coe] at hU hV
  have hA : S.card ≤ 2^q*(ambient U).card := by rwa [stable_ambient_card]
  have hB : T.card ≤ 2^q*(ambient V).card := by rwa [stable_ambient_card]
  have h₀ := hc.left.nonempty.card_pos
  have h₁ := hc.right.nonempty.card_pos
  let _ := (Finset.card_pos.mp (Nat.pos_of_mul_pos_left (h₀.trans_le hA))).to_subtype
  let _ := (Finset.card_pos.mp (Nat.pos_of_mul_pos_left (h₁.trans_le hB))).to_subtype
  have ho := hx.balance (Sparse.ambient_subset U) (Sparse.ambient_subset V) hA hB
  apply excludes hk (force hk hg ho)
  let r₀ : ↥(ambient U) → ↥U := fun i =>
    ⟨(mem_ambient.mp i.property).choose,(mem_ambient.mp i.property).choose_spec.1⟩
  let s₀ : ↥(ambient V) → ↥V := fun i =>
    ⟨(mem_ambient.mp i.property).choose,(mem_ambient.mp i.property).choose_spec.1⟩
  have hu (i : ↥(ambient U)) : (r₀ i).val.val = i.val :=
    (mem_ambient.mp i.property).choose_spec.2
  have hv (i : ↥(ambient V)) : (s₀ i).val.val = i.val :=
    (mem_ambient.mp i.property).choose_spec.2
  convert ht.restrict r₀ s₀ using 1
  funext i j
  change f (l i.val) (e j.val) = f (l (r₀ i).val.val) (e (s₀ j).val.val)
  rw [hu,hv]

end LogRank.ProductRate
