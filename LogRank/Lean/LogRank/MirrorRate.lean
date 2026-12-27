module

public import LogRank.TensorFibers

/-!
The symmetric lift crosses the two column arguments. This changes
neither the column space nor any rank after restricting the rows.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Dilute

open ProductGrowth Matrix Finset Paired
variable {X Y T Z : Type} [Fintype X] [Fintype Y] [Fintype T] [Fintype Z]
    {a b c d : ℕ} {f : X → Y → Bool} {g : T → Z → Bool}

omit [Fintype X] [Fintype T] [Fintype Y] [Fintype Z] in
theorem columns_table (f : X → Y → Bool) (g : T → Z → Bool) :
    columns (table f g) =
      pull (Prod.fst : X × T → X) (columns f) * pull Prod.snd (columns g) := by
  rw [pull_columns,pull_columns]
  let u := (bitMatrix (fun p : X × T => f p.1)).col
  let v := (bitMatrix (fun p : X × T => g p.2)).col
  have he : (bitMatrix (table f g)).col = pairs u v := by
    funext i x
    exact entry f g x i
  change family _ = family u * family v
  rw [he,pairs_span]

theorem rank_all (f : X → Y → Bool) :
    (bitMatrix f).rank ≤ (bitMatrix (strip f univ)).rank :=
  rank_pullInputs (strip f univ) (fun x => ⟨x,mem_univ _⟩) id

theorem rank_table (f : X → Y → Bool) (g : T → Z → Bool) :
    (bitMatrix (table f g)).rank = (bitMatrix f).rank*(bitMatrix g).rank := by
  apply le_antisymm
  · rw [← dim_columns,columns_table]
    exact (dim_mul _ _).trans (Nat.mul_le_mul
      ((dim_pull _ _).trans_eq (dim_columns _)) ((dim_pull _ _).trans_eq (dim_columns _)))
  apply (fiber_lower f g univ univ (rank_all f)
    (fun x _ => ⟨univ,rank_all g,fun _ _ => mem_univ _⟩)).trans
  exact rank_pullInputs _ (Subtype.val : ↥(univ : Finset (X × T)) → X × T) id

def mirror (f : X → Y → Bool) : (X × Y) → (X × Y) → Bool :=
  fun i j => table f (Function.swap f) i j.swap

omit [Fintype X] [Fintype Y] in
theorem symmetric (f : X → Y → Bool) : Function.swap (mirror f) = mirror f := by
  funext i j
  change (f j.1 i.2 && f i.1 j.2) = (f i.1 j.2 && f j.1 i.2)
  exact Bool.and_comm _ _

omit [Fintype X] [Fintype Y] in
theorem columns_mirror (f : X → Y → Bool) :
    columns (mirror f) = columns (table f (Function.swap f)) := by
  have he : (bitMatrix (mirror f)).col =
      (bitMatrix (table f (Function.swap f))).col ∘ Prod.swap := rfl
  rw [columns,columns,he,Prod.swap_surjective.range_comp]

theorem rank_mirror (f : X → Y → Bool) :
    (bitMatrix (mirror f)).rank = (bitMatrix f).rank ^ 2 := by
  rw [← dim_columns,columns_mirror,dim_columns,rank_table,swap_rank,pow_two]

def Universal (f : X → Y → Bool) (a b : ℕ) : Prop :=
  ∀ (I : Type) (_ : Fintype I) (l : I → X), Bound (pull l (columns f)) a b

omit [Fintype Y] in
theorem Universal.direct (h : Universal f a b) :
    Bound (columns f) a b := by
  simpa only [pull_columns,id_eq] using h X inferInstance id

omit [Fintype X] [Fintype Y] [Fintype T] [Fintype Z] in
theorem Universal.product (h : Universal f a b) (k : Universal g c d) :
    Universal (table f g) (a*c) (b*d) := by
  intro I i l
  rw [columns_table,pull_mul,pull_comp,pull_comp]
  exact (h _ i _).product (k _ i _)

omit [Fintype X] [Fintype Y] in
theorem Universal.weaken (h : Universal f a b)
    (ha : 0 < a) (hd : c*b ≤ d*a) : Universal f c d :=
  fun I i l => (h I i l).weaken ha hd

omit [Fintype Y] in
theorem basic (f : X → Y → Bool) (hr : 3 ≤ (bitMatrix f).rank) :
    Universal f 3 (2*(bitMatrix f).rank) := by
  intro I i l
  exact single hr ((dim_pull _ _).trans_eq (dim_columns _))

theorem mirror_bound (f : X → Y → Bool) (hr : 3 ≤ (bitMatrix f).rank) :
    Universal (mirror f) 2 (bitMatrix (mirror f)).rank := by
  have hu := (basic f hr).product (basic (Function.swap f) (by rwa [swap_rank]))
  rw [swap_rank f] at hu
  have he := hu.weaken (c := 2) (d := (bitMatrix (mirror f)).rank) (by decide)
    (by rw [rank_mirror,show ∀ r : ℕ, 2*(2*r*(2*r)) = r^2*8 by intro; ring]
        exact Nat.mul_le_mul_left _ (by decide : 8 ≤ 3*3))
  intro I i l
  rw [columns_mirror]
  exact he I i l

end LogRank.Dilute
