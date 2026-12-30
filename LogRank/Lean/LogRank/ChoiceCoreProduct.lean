module

public import LogRank.ChoiceCore
public import LogRank.RelayCostPower

/-! When the payload has a zero, one branch retains a product of
all three selectors and the entire payload table. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ChoiceTree

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y A B : Type}

variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

private theorem tensor_floor (F : Matrix X Y ℝ) (G : Matrix A B ℝ)
    (M : Matrix (X × A) (Y × B) ℝ)
    (h : ∀ x a y b, M (x,a) (y,b) = F x y * G a b) :
    F.rank * G.rank ≤ M.rank := by
  obtain ⟨c,hc,_⟩ := code_columns F
  obtain ⟨e,he,_⟩ := code_columns G
  let F' := F.submatrix id c
  let G' := G.submatrix id e
  have hF : LinearIndependent ℝ F'.col := hc
  have hG : LinearIndependent ℝ G'.col := he
  choose u hu using fun i : Fin F.rank =>
    hF.vecMul_surjective (fun j => if i = j then 1 else 0)
  choose v hv using fun i : Fin G.rank =>
    hG.vecMul_surjective (fun j => if i = j then 1 else 0)
  let L : Matrix (Fin F.rank × Fin G.rank) (X × A) ℝ :=
    Matrix.of fun i t => u i.1 t.1 * v i.2 t.2
  let R := M.submatrix id (fun i : Fin F.rank × Fin G.rank => (c i.1,e i.2))
  have hid : L * R = 1 := by
    ext ⟨i,j⟩ ⟨k,l⟩
    rw [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply]
    have h₁ : ∑ x, u i x * F x (c k) = if i = k then 1 else 0 := congrFun (hu i) k
    have h₂ : ∑ a, v j a * G a (e l) = if j = l then 1 else 0 := congrFun (hv j) l
    calc
      _ = (∑ x, u i x * F x (c k)) * (∑ a, v j a * G a (e l)) := by
        rw [Finset.sum_mul]
        apply sum_congr rfl
        intro x _
        rw [Finset.mul_sum]
        apply sum_congr rfl
        intro a _
        simp only [L,R,of_apply,submatrix_apply,id_eq,h]
        ring
      _ = _ := by
        rw [h₁,h₂]
        by_cases hi : i = k <;> simp [hi]
  have hr := (rank_mul_le_right L R).trans (rank_submatrix_le _ _ _)
  rwa [hid,rank_one,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hr

theorem rank_lower_product (f : X → Y → Bool) (g : A → B → Bool)
    (hg : ∃ a b, g a b = false) :
    (commMatrix f).rank^3 * (commMatrix g).rank ≤ (commMatrix (gate f g)).rank := by
  obtain ⟨a₀,b₀,h₀⟩ := hg
  let l (x : (Fin 3 → X) × A) : Input X A :=
    (x.1,fun w => if ∀ i, w i = true then x.2 else a₀)
  let r (y : (Fin 3 → Y) × B) : Input Y B :=
    (y.1,fun w => if ∀ i, w i = true then y.2 else b₀)
  let M := (commMatrix (gate f g)).submatrix l r
  apply (Nat.mul_le_mul_right _ (RelayCost.power_floor (commMatrix f) 3)).trans
  apply le_trans _ (rank_submatrix_le (commMatrix (gate f g)) l r)
  apply tensor_floor _ _ M
  intro x a y b
  simp only [M,l,r,submatrix_apply,gate,commMatrix,RelayCost.power,of_apply]
  by_cases hh : ∀ i, f (x i) (y i) = true
  · simp [hh]
  obtain ⟨i,hi⟩ := not_forall.mp hh
  rw [ite_eq_right hh,ite_eq_right hh,h₀,prod_eq_zero (mem_univ i) (ite_eq_right hi)]
  simp

end LogRank.ChoiceTree
