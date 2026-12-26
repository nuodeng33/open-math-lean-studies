module

public import RankCompetition.NR01.TransferScaleCoordinates

/-! At a chosen primitive power, products with a determined
image form a field. A two-term remainder can therefore be
treated by recovering either term by rational operations. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Real
open scoped Classical

namespace RankCompetition.NR01.Transfer.Scale
open OddPower

variable {n k r : ℕ} {a b c : ℝ}

def Defined (n k : ℕ) (a : ℝ) := ∃ b, Rel n k a b

lemma Defined.sub (h : Defined n k a) (g : Defined n k b) : Defined n k (a-b) := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨y,hy⟩ := g
  exact ⟨_,hx.sub hy⟩

lemma Defined.mul (h : Defined n k a) (g : Defined n k b) : Defined n k (a*b) := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨y,hy⟩ := g
  exact ⟨_,hx.mul hy⟩

lemma Defined.cancel (hn : 0 < n) (hk : Nat.Coprime k n) (h : Defined n k (a*b))
    (g : Defined n k b) (hb : b ≠ 0) : Defined n k a := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨y,hy⟩ := g
  have hy' := hy.nonzero hn hk hb
  refine ⟨x/y,Rel.cancel ?_ hy hy'⟩
  rwa [div_mul_cancel₀ _ hy']

lemma Defined.total {I : Type*} {S : Finset I} {f : I → ℝ}
    (h : ∀ i ∈ S, Defined n k (f i)) : Defined n k (∑ i ∈ S, f i) := by
  unfold Defined at h
  choose! y hy using h
  exact ⟨_,Rel.sum S hy⟩

lemma Entries.two {X : Table n r} {a b : Fin r} (h : Entries X)
    (hn : 0 < n) (hne : a ≠ b)
    (hd : ∀ l, l ≠ a → l ≠ b → ∀ i j, Defined n k (X i l j))
    (i j) : Defined n k (X i a j + X i b j) := by
  have hs := h.total i j
  rw [← add_sum_erase _ _ (mem_univ a),← add_sum_erase _ _
    (mem_erase.mpr ⟨hne.symm,mem_univ b⟩ : b ∈ univ.erase a),← add_assoc] at hs
  rw [eq_sub_of_add_eq hs]
  exact Defined.sub ⟨_,entry hn k i j⟩ (Defined.total fun l hl =>
    hd l (mem_erase.mp (mem_erase.mp hl).2).1 (mem_erase.mp hl).1 i j)

end RankCompetition.NR01.Transfer.Scale
