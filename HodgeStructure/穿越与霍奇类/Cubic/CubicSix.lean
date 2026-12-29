import CubicPell
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace CubicBlocks

abbrev Place := Fin 6
def Fits (M : Place → Block) (d : Place → ℤ) := ∀ i, Valid (M i) (d i)

abbrev Family := {z : (Place → Block) × (Place → ℤ) //
  Fits z.1 z.2 ∧ ∑ i, z.2 i ≤ 12}

theorem minAll {M : Place → Block} {d : Place → ℤ} (h : Fits M d) :
    12 ≤ ∑ i, d i := by
  have b : ∑ _i : Place, (2 : ℤ) ≤ ∑ i, d i :=
    Finset.sum_le_sum fun i _ => minCost (h i)
  simpa [Place] using b

theorem forceTwo {M : Place → Block} {d : Place → ℤ} (h : Fits M d)
    (he : ∑ i, d i ≤ 12) (j : Place) : d j = 2 := by
  have c : ∑ _i : Place, (2 : ℤ) = ∑ i, d i := by
    have h1 := minAll h
    simpa [Place] using (le_antisymm h1 he)
  by_contra hn
  exact (Finset.sum_lt_sum (s := Finset.univ) (f := fun _i : Place => (2 : ℤ))
    (g := d) (fun i _ => minCost (h i))
      ⟨j, Finset.mem_univ _, lt_of_le_of_ne (minCost (h j)) (Ne.symm hn)⟩).ne c

def encode (b : Place → Bool) : Family :=
  ⟨(fun i => pick (b i), fun _ => 2),fun i => pick_valid (b i),by simp [Place]⟩

def decode (z : Family) : Place → Bool := fun i => readBit (z.val.1 i)

theorem roundtrip (z : Family) : encode (decode z) = z := by
  rcases z with ⟨⟨M,d⟩, h,hb⟩
  have hd : ∀ i, d i = 2 := forceTwo (M := M) (d := d) h hb
  apply Subtype.ext
  apply Prod.ext
  · funext i
    have h1 : Valid (M i) (d i) := h i
    rw [hd i] at h1
    exact (exact_pick h1).symm
  · exact (funext hd).symm

def choices : Family ≃ (Place → Bool) :=
  ⟨decode,encode,roundtrip,fun b => funext fun i => read_pick (b i)⟩

noncomputable instance : Fintype Family := Fintype.ofEquiv _ choices.symm

theorem sixtyFour : Fintype.card Family = 64 := by
  rw [Fintype.card_congr choices]
  simp [Place]

end CubicBlocks
