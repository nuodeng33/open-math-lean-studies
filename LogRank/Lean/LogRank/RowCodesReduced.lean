module

public import LogRank.RowCodes

/-! Removing repeated rows and columns preserves the real rank,
both rectangle-cover profiles and every achievable bit budget.
The representative table is a submatrix of the original one. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank

open LogRankConjecture

variable {X Y U V : Type} {d k : ℕ} {b : Bool} {f : X → Y → Bool}

theorem pull_protocol {X Y U V : Type*} (P : Protocol X Y) (l : U → X) (r : V → Y) :
    ∃ Q : Protocol U V, Q.depth = P.depth ∧ ∀ u v, Q.eval u v = P.eval (l u) (r v) := by
  induction P with
  | leaf a => exact ⟨.leaf a,rfl,fun _ _ => rfl⟩
  | sendLeft g next ih =>
    choose Q hd he using ih
    refine ⟨.sendLeft (g ∘ l) Q,?_,fun u v => he _ u v⟩
    simp only [Protocol.depth,hd]
  | sendRight g next ih =>
    choose Q hd he using ih
    refine ⟨.sendRight (g ∘ r) Q,?_,fun u v => he _ u v⟩
    simp only [Protocol.depth,hd]

theorem Computes.pullInputs (h : Computes f d) (l : U → X) (r : V → Y) :
    Computes (fun u v => f (l u) (r v)) d := by
  obtain ⟨P,hf,hd⟩ := h
  obtain ⟨Q,hq,he⟩ := pull_protocol P l r
  exact ⟨Q,by rw [← hf]; exact funext fun u => funext (he u),hq.trans_le hd⟩

theorem Covers.pullInputs (h : Covers f b k) (l : U → X) (r : V → Y) :
    Covers (fun u v => f (l u) (r v)) b k := by
  obtain ⟨A,B,h⟩ := h
  exact ⟨fun i => l ⁻¹' A i,fun i => r ⁻¹' B i,fun u v => h (l u) (r v)⟩

theorem rank_pullInputs [Finite Y] [Finite V] (f : X → Y → Bool) (l : U → X) (r : V → Y) :
    (bitMatrix (fun u v => f (l u) (r v))).rank ≤ (bitMatrix f).rank :=
  Matrix.rank_submatrix_le (bitMatrix f) l r

def representative {X U : Type} (g : X → U) (a : Set.range g) : X :=
  a.property.choose

theorem representative_apply {X U : Type} (g : X → U) (a : Set.range g) :
    g (representative g a) = a.val := a.property.choose_spec

theorem representative_injective {X U : Type} (g : X → U) :
    Function.Injective (representative g) := by
  intro a b h
  apply Subtype.ext
  rw [← representative_apply g a,← representative_apply g b,h]

/-- The representative table uses actual inputs as its representatives
even when one of the original input types is empty. -/
def reduced (f : X → Y → Bool) (a : Set.range f) (c : Set.range (Function.swap f)) : Bool :=
  f (representative f a) (representative (Function.swap f) c)

theorem reduced_row_eval (f : X → Y → Bool) (a : Set.range f) (y : Y) :
    reduced f a (Set.rangeFactorization (Function.swap f) y) = a.val y := by
  unfold reduced
  have ht := congrFun (representative_apply (Function.swap f)
    (Set.rangeFactorization (Function.swap f) y)) (representative f a)
  exact ht.trans (congrFun (representative_apply f a) y)

theorem reduced_col_eval (f : X → Y → Bool) (x : X) (c : Set.range (Function.swap f)) :
    reduced f (Set.rangeFactorization f x) c = c.val x := by
  unfold reduced
  have ht := congrFun (representative_apply f (Set.rangeFactorization f x))
    (representative (Function.swap f) c)
  exact ht.trans (congrFun (representative_apply (Function.swap f) c) x)

theorem reduced_recover (f : X → Y → Bool) :
    (fun x y => reduced f (Set.rangeFactorization f x)
      (Set.rangeFactorization (Function.swap f) y)) = f :=
  funext fun x => funext fun y => reduced_row_eval f (Set.rangeFactorization f x) y

theorem reduced_rows (f : X → Y → Bool) : Function.Injective (reduced f) := by
  intro a b h
  apply Subtype.ext
  funext y
  rw [← reduced_row_eval f a,← reduced_row_eval f b,h]

theorem reduced_columns (f : X → Y → Bool) : Function.Injective (Function.swap (reduced f)) := by
  intro a b h
  apply Subtype.ext
  funext x
  rw [← reduced_col_eval f x a,← reduced_col_eval f x b]
  exact congrFun h _

theorem reduced_computes (f : X → Y → Bool) : Computes (reduced f) d ↔ Computes f d := by
  refine ⟨fun h => ?_,fun h => h.pullInputs (representative f) (representative (Function.swap f))⟩
  have hh := h.pullInputs (Set.rangeFactorization f) (Set.rangeFactorization (Function.swap f))
  rwa [reduced_recover] at hh

theorem reduced_covers (f : X → Y → Bool) (b : Bool) (k : ℕ) :
    Covers (reduced f) b k ↔ Covers f b k := by
  refine ⟨fun h => ?_,fun h => h.pullInputs (representative f) (representative (Function.swap f))⟩
  have hh := h.pullInputs (Set.rangeFactorization f) (Set.rangeFactorization (Function.swap f))
  rwa [reduced_recover] at hh

theorem reduced_rank [Finite Y] (f : X → Y → Bool) :
    (bitMatrix (reduced f)).rank = (bitMatrix f).rank := by
  refine le_antisymm (rank_pullInputs f (representative f)
    (representative (Function.swap f))) ?_
  have hh := rank_pullInputs (reduced f) (Set.rangeFactorization f)
    (Set.rangeFactorization (Function.swap f))
  rwa [reduced_recover] at hh

theorem reduced_cost [Fintype X] [Fintype Y] (f : X → Y → Bool) :
    detCommComplexity (reduced f) = detCommComplexity f := by
  exact le_antisymm ((reduced_computes f).mpr (computes_min f)).cost_le
    ((reduced_computes f).mp (computes_min (reduced f))).cost_le

/-- A duplicate-free submatrix of bounded dimensions, with unchanged
rank, communication cost, and rectangle-cover requirements at both
colours. The maps back onto this submatrix are local to each player. -/
theorem finite_reduction [Fintype X] [Fintype Y] (f : X → Y → Bool) :
    ∃ n m : ℕ, n ≤ 2 ^ (bitMatrix f).rank ∧ m ≤ 2 ^ (bitMatrix f).rank ∧
      ∃ (l : Fin n ↪ X) (r : Fin m ↪ Y),
      let g := fun i j => f (l i) (r j)
      Function.Injective g ∧ Function.Injective (Function.swap g) ∧
      (∃ (a : X → Fin n) (c : Y → Fin m), ∀ x y, g (a x) (c y) = f x y) ∧
      (bitMatrix g).rank = (bitMatrix f).rank ∧
      detCommComplexity g = detCommComplexity f ∧
      (∀ d, Computes g d ↔ Computes f d) ∧
      (∀ b k, Covers g b k ↔ Covers f b k) := by
  let p := Fintype.equivFin (Set.range f)
  let q := Fintype.equivFin (Set.range (Function.swap f))
  let l := p.symm.toEmbedding.trans ⟨representative f,representative_injective f⟩
  let r := q.symm.toEmbedding.trans ⟨representative (Function.swap f),
      representative_injective (Function.swap f)⟩
  let g := fun i j => f (l i) (r j)
  let a := p ∘ Set.rangeFactorization f
  let c := q ∘ Set.rangeFactorization (Function.swap f)
  have recov (x : X) (y : Y) : g (a x) (c y) = f x y := by
    change reduced f (p.symm (p (Set.rangeFactorization f x)))
      (q.symm (q (Set.rangeFactorization (Function.swap f) y))) = f x y
    rw [p.symm_apply_apply,q.symm_apply_apply,reduced_row_eval]
    rfl
  have eq : (fun x y => g (a x) (c y)) = f := funext fun x => funext (recov x)
  have comp (d) : Computes g d ↔ Computes f d := by
    refine ⟨fun h => ?_,fun h => h.pullInputs l r⟩
    have hh := h.pullInputs a c
    rwa [eq] at hh
  refine ⟨_,_,row_card f,column_card f,l,r,?_,?_,⟨a,c,recov⟩,?_,?_,comp,?_⟩
  · intro i j h
    apply p.symm.injective
    apply reduced_rows f
    funext v
    have he : reduced f (p.symm i) (q.symm (q v)) = reduced f (p.symm j) (q.symm (q v)) :=
      congrFun h (q v)
    rwa [q.symm_apply_apply] at he
  · intro i j h
    apply q.symm.injective
    apply reduced_columns f
    funext v
    have he : reduced f (p.symm (p v)) (q.symm i) = reduced f (p.symm (p v)) (q.symm j) :=
      congrFun h (p v)
    rw [p.symm_apply_apply] at he
    exact he
  · refine le_antisymm (rank_pullInputs f l r) ?_
    have hh := rank_pullInputs g a c
    rwa [eq] at hh
  · exact le_antisymm ((comp _).mpr (computes_min f)).cost_le
      ((comp _).mp (computes_min g)).cost_le
  intro b k
  refine ⟨fun h => ?_,fun h => h.pullInputs l r⟩
  have hh := Covers.pullInputs (f := g) h a c
  rwa [eq] at hh

/-- To prove a rank-dependent communication bound at a fixed rank cap,
it suffices to handle duplicate-free finite tables of bounded size. -/
theorem computes_of_bounded_tables {s : ℕ}
    (h : ∀ n m : ℕ, n ≤ 2^s → m ≤ 2^s →
      ∀ g : Fin n → Fin m → Bool, Function.Injective g →
        Function.Injective (Function.swap g) → (bitMatrix g).rank ≤ s → Computes g d)
    [Fintype X] [Fintype Y] (f : X → Y → Bool) (hf : (bitMatrix f).rank ≤ s) :
    Computes f d := by
  obtain ⟨n,m,hn,hm,l,r,hl,hr,_,he,_,hc,_⟩ := finite_reduction f
  have hs := Nat.pow_le_pow_right (by decide : 0 < 2) hf
  exact (hc d).mp (h n m (hn.trans hs) (hm.trans hs) _ hl hr (he.trans_le hf))

/-- The same bounded reduction for monochromatic rectangle covers. -/
theorem covers_of_bounded_tables {s : ℕ}
    (h : ∀ n m : ℕ, n ≤ 2^s → m ≤ 2^s →
      ∀ g : Fin n → Fin m → Bool, Function.Injective g →
        Function.Injective (Function.swap g) → (bitMatrix g).rank ≤ s → Covers g b k)
    [Fintype X] [Fintype Y] (f : X → Y → Bool) (hf : (bitMatrix f).rank ≤ s) :
    Covers f b k := by
  obtain ⟨n,m,hn,hm,l,r,hl,hr,_,he,_,_,hc⟩ := finite_reduction f
  have hs := Nat.pow_le_pow_right (by decide : 0 < 2) hf
  exact (hc b k).mp (h n m (hn.trans hs) (hm.trans hs) _ hl hr (he.trans_le hf))

end LogRank
