import KSFinalUcIntrinsic

namespace KSFinal
noncomputable section
namespace UniversalCost
open Rounding SurfaceBridge Helly Surface CellCost Dyadic.Fermat Dyadic.Fermat.Letter

open scoped Classical
variable {a r N : ℕ} {W : Tag r→Word}

def binary (F : Tag r→Fin N→Prop) (i : Fin N) (j : Tag r) : ℕ := if F j i then 0 else 1

theorem binary_total (F : Tag r→Fin N→Prop) (i : Fin N) :
    total (binary F i)≤r+2 := by
  calc
    _ ≤ ∑ _j : Tag r, (1:ℕ) := by
      apply Finset.sum_le_sum
      intro j _
      unfold binary
      split <;> omega
    _ = _ := by simp [Tag]

theorem binary_zero {F : Tag r→Fin N→Prop} (h : ∀ i,∃ j,F j i) (i : Fin N) :
    ∃ j,binary F i j=0 := (h i).imp fun _ hj => ite_eq_left hj

theorem pure_binary (F : Tag r→Fin N→Prop) : pure (binary F)=F := by
  funext j i
  simp [pure,binary]

/-- Exact simultaneous requests only. No length, cost or form is
    prescribed in the lower bound for the universal number of levels. -/
def Universal (k a : ℕ) := ∀ N : ℕ, ∀ F : Fin k→Fin N→Prop,
  (∀ i,∃ j,F j i) →
  ∃ (S : Fin N→Word) (n : Fin N→ℕ), (∀ i,Best a (S i) (n i)) ∧
    ∀ I : Finset (Fin N), (∃ p : Price a,∀ i∈I,quote p (S i)=(n i:ℝ)) ↔
      (∃ j,∀ i∈I,F j i)

theorem quote_exact {U : Word} {n : ℕ} {p : Price a} (h : Best a U n) :
    quote p U=(n:ℝ) ↔ close p 0 U n := by
  have he := allowed p (show Build a U n from h.1)
  rw [close,add_zero]
  exact ⟨fun h' => h'.ge,fun h' => le_antisymm he h'⟩

theorem universal (r : ℕ) : Universal (r+2) (r+2) := by
  intro N F hF
  obtain ⟨W,h⟩ := team_exists r
  let S := fun i => target W (r+2) (binary F i)
  let n := fun _i : Fin N => price r (r+2)
  have hb (i) : Best (r+2) (S i) (n i) :=
    (form h (binary_total F) (binary_zero hF) i).2.2.2
  refine ⟨S,n,hb,?_⟩
  intro I
  have he := common h (binary_total F) I
  rw [pure_binary] at he
  refine Iff.trans ?_ he
  exact exists_congr fun p => forall_congr' fun i => forall_congr' fun _ => quote_exact (hb i)

end UniversalCost
end
end KSFinal
