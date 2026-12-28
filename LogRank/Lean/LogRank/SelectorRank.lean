module

public import LogRank.PrivateSelector

/-! The selector incurs at most one extra rank in the full dictionary,
even when its rows encode every possible subset of the vertex set. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Contexts.Selector

open Finset Address
variable {X : Type} [DecidableEq X] [Fintype X] {g : X → X → Bool}
variable {J : Type} [Fintype J] [DecidableEq J] [Nonempty X] {c : X ↪ (J → Bool)}

open Matrix

abbrev Query (J X : Type) := Lookup (J ⊕ X) Bool

def chosen (c : X ↪ (J → Bool)) (D : Query J X) :=
  Function.invFun c (fun j => D (Sum.inl j) false)

def ret (c : X ↪ (J → Bool)) (D : Query J X) (b : Bool) :=
  D (Sum.inr (chosen c D)) b

theorem single_query (c : X ↪ (J → Bool)) (g : X → X → Bool) (v : X) (D : Query J X) :
    full (read c) (addr g) v D = ret c D (g (chosen c D) v) := by
  have he : (fun j => decide (Sum.inl j ∈ active (addr g) v D)) =
      (fun j => D (Sum.inl j) false) := by
    funext j
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,active,mem_filter,mem_univ,true_and]
    rfl
  unfold full read
  rw [he]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,active,mem_filter,mem_univ,true_and]
  rfl

def wire (c : X ↪ (J → Bool)) (x : X) : Query J X :=
  Sum.elim (fun j _ => c x j) (fun _ => id)

theorem lower (c : X ↪ (J → Bool)) (g : X → X → Bool) :
    (bitMatrix g).rank ≤ (bitMatrix (full (read c) (addr g))).rank := by
  let M := bitMatrix (full (read c) (addr g))
  have he : M.submatrix id (wire c) = (bitMatrix g)ᵀ := by
    ext v x
    simp [M,single_query,chosen,wire,ret,Function.leftInverse_invFun c.injective x]
  have hh := M.rank_submatrix_le id (wire c)
  rwa [he,rank_transpose] at hh

theorem upper (c : X ↪ (J → Bool)) (g : X → X → Bool) :
    (bitMatrix (full (read c) (addr g))).rank ≤ (bitMatrix g).rank + 1 := by
  let A := (bitMatrix g)ᵀ.submatrix id (chosen c)
  let b := fun (D : Query J X) (t : Bool) => if ret c D t then (1 : ℝ) else 0
  let L := diagonal (fun D => b D true - b D false)
  let J₀ := vecMulVec (fun _ : X => (1 : ℝ)) (fun D => b D false)
  have he : bitMatrix (full (read c) (addr g)) = A * L + J₀ := by
    ext v D
    simp only [bitMatrix_apply,single_query,Matrix.add_apply,L,mul_diagonal,A,
      submatrix_apply,transpose_apply,id_eq,J₀,vecMulVec_apply,one_mul]
    cases g (chosen c D) v <;> simp [b]
  have hr : A.rank ≤ (bitMatrix g).rank := by
    simpa only [rank_transpose] using (bitMatrix g)ᵀ.rank_submatrix_le id (chosen c)
  rw [he]
  exact (add_rank _ _).trans (Nat.add_le_add ((rank_mul_le_left A L).trans hr)
    (rank_vecMulVec_le _ _))

theorem selector (c : X ↪ (J → Bool)) (h : ∀ x, g x x = true) :
    Changes g (addr g) (gates (read c) (word c)) ∧
    (bitMatrix g).rank ≤ (bitMatrix (full (read c) (addr g))).rank ∧
    (bitMatrix (full (read c) (addr g))).rank ≤ (bitMatrix g).rank + 1 ∧
    Fintype.card X ≤ (bitMatrix (responses (read c) (word c))).rank :=
  ⟨describes c h,lower c _,upper c _,response_lower c⟩

end LogRank.Contexts.Selector
