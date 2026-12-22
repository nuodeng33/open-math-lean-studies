module

public import StructureCompetition.BinaryForms.SineSplit

/-! Cyclically shifted angular differences in a half-turn, with each mean determined by the shift alone. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {m : ℕ} {α ξ : Fin m → ℝ} {b : ℝ}

structure Interlaced (b : ℝ) (α ξ : Fin m → ℝ) : Prop where
  lo : ∀ i, b≤α i
  next : ∀ i, α i<ξ i
  hi : ∀ i, ξ i<b+π
  order : ∀ i j, i<j → ξ i<α j

def arcDifference (α ξ : Fin m → ℝ) (i k : Fin m) :=
  ξ i-α (i-k)+(if i<k then π else 0)

def arcMean (α ξ : Fin m → ℝ) := (∑ i, (ξ i-α i))/m

theorem Interlaced.rise (h : Interlaced b α ξ) : StrictMono α :=
  fun i j hij => (h.next i).trans (h.order i j hij)

theorem Interlaced.difference (h : Interlaced b α ξ) (i k : Fin m) :
    arcDifference α ξ i k∈Ioo 0 π := by
  rw [arcDifference]
  split
  · rename_i hi
    have hl : i < i-k := by
      rw [Fin.lt_def,Fin.val_sub,Nat.mod_eq_of_lt (by omega : m-k.val+i.val<m)]
      omega
    exact ⟨by linarith only [h.hi (i-k),h.lo i,h.next i,h.next (i-k)],
      by linarith only [h.order _ _ hl]⟩
  rename_i hi
  have hl : i-k ≤ i := by rw [Fin.le_def,Fin.sub_val_of_le (not_lt.mp hi)];omega
  exact ⟨by linarith only [h.rise.monotone hl,h.next i],
    by linarith only [h.lo (i-k),h.hi i]⟩

theorem difference_sin (α ξ : Fin m → ℝ) (i k : Fin m) :
    |sin (arcDifference α ξ i k)|=|sin (ξ i-α (i-k))| := by
  rw [arcDifference]
  split
  · rw [sin_add_pi,abs_neg]
  rw [add_zero]

theorem difference_mean [NeZero m] (α ξ : Fin m → ℝ) (k : Fin m) :
    (∑ i, arcDifference α ξ i k)/m=arcMean α ξ+k.val*step m := by
  have he : ∑ i : Fin m, α (i-k)=∑ i, α i := (Equiv.subRight k).sum_comp α
  have hs : ∑ i : Fin m, (if i<k then π else 0)=(k.val:ℝ)*π := by
    rw [←Finset.sum_filter,show Finset.univ.filter (fun i => i<k)=Finset.Iio k by ext; simp,
      Finset.sum_const,Fin.card_Iio,nsmul_eq_mul]
  simp only [arcDifference,arcMean,Finset.sum_add_distrib,Finset.sum_sub_distrib,he,hs,step]
  ring

end
end StructureCompetition.BinaryForms
