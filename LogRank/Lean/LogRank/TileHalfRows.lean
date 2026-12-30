module

public import LogRank.TileHalfCount
public import LogRank.TileHalfGram

/-! A row with a residue relation is halved after adding earlier rows. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Tile

open Matrix Finset
open scoped Classical
variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {G : Type} [AddCommGroup G] {L : Submodule ℤ E}

/-- The diagonal of the transformation from the initial list to twice the new list. -/
def halfDiag (v : Fin n → G) (i : Fin n) : ℝ :=
  if i ∈ pivots v then 2 else 1

theorem half_row (π : L →+ G)
    (double : ∀ x : L, π x = 0 → ∃ y : L, x = y+y)
    (b : Fin n → L) (i : Fin n) :
    ∃ (c : L) (s : Finset (Fin n)), (∀ j ∈ s, j < i) ∧
      (2:ℝ) • (c : E) = halfDiag (π ∘ b) i • (b i : E) + ∑ j ∈ s, (b j : E) := by
  by_cases h : earlier (π ∘ b) i
  · have hd : halfDiag (π ∘ b) i = 1 := by simp [halfDiag,pivots,h]
    obtain ⟨s,hs,he⟩ := h
    have hz : π (b i + ∑ j ∈ s, b j) = 0 := by rw [map_add,map_sum]; exact he
    obtain ⟨c,hc⟩ := double _ hz
    refine ⟨c,s,hs,?_⟩
    rw [hd,one_smul,two_smul]
    have hx := congrArg (fun a : L => (a : E)) hc.symm
    simpa only [Submodule.coe_add,Submodule.coe_sum] using hx
  exact ⟨b i,∅,by simp,by simp [halfDiag,pivots,h]⟩

theorem half_matrix (π : L →+ G)
    (double : ∀ x : L, π x = 0 → ∃ y : L, x = y+y)
    (b : Fin n → L) :
    ∃ (c : Fin n → L) (A : Matrix (Fin n) (Fin n) ℝ),
      A.det = 2^(pivots (π ∘ b)).card ∧
      ∀ i, (2:ℝ) • (c i : E) = ∑ j, A i j • (b j : E) := by
  choose c s hs he using half_row π double b
  let v := π ∘ b
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
    (if i = j then halfDiag v i else 0) + (if j ∈ s i then 1 else 0)
  have ht : A.IsLowerTriangular := by
    intro i j h
    have hij : i < j := h
    have hn : j ∉ s i := fun hj => (hs i j hj).not_ge hij.le
    simp [A,hij.ne,hn]
  refine ⟨c,A,?_,?_⟩
  · have hd (i : Fin n) : A i i = halfDiag v i := by
      have hn : i ∉ s i := fun hi => (lt_irrefl _) (hs i i hi)
      simp [A,hn]
    rw [Matrix.det_of_isLowerTriangular A ht]
    simp only [hd,halfDiag]
    rw [← Finset.prod_filter,prod_const]
    simp [v]
  intro i
  rw [he i]
  simp only [A,Matrix.of_apply,add_smul,Finset.sum_add_distrib,ite_smul,zero_smul,one_smul]
  rw [Finset.sum_ite_eq,← Finset.sum_filter]
  simp [v]

end LogRank.Tile
