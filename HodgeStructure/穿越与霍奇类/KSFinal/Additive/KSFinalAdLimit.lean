import KSFinalAdRay

namespace KSFinal
noncomputable section
namespace AdditiveCost
open scoped Classical
variable {G : Type} [AddCommGroup G]

def row (S : Set (G×ℝ)) (x : G) : Set ℝ := {t | (x,t)∈S}
def height (S : Set (G×ℝ)) (x : G) : ℝ := sSup (row S x)

variable {S : Set (G×ℝ)}

theorem filled_bound (h : Valid S) (hf : Filled S) (x : G) : BddAbove (row S x) := by
  obtain ⟨t,ht⟩ := hf (-x)
  refine ⟨-t,?_⟩
  intro y hy
  linarith [h.pair (show (x,y)∈S from hy) ht]

theorem height_upper (h : Valid S) (hf : Filled S) {x : G} {t : ℝ} (ht : (x,t)∈S) :
    t≤height S x := le_csSup (filled_bound h hf x) ht

omit [AddCommGroup G] in
theorem height_le (hf : Filled S) {x : G} {t : ℝ} (ht : ∀ r, (x,r)∈S → r≤t) :
    height S x≤t := csSup_le (show (row S x).Nonempty from hf x) ht

theorem height_zero (h : Valid S) (hf : Filled S) : height S 0=0 :=
  le_antisymm (height_le hf h.safe) (height_upper h hf h.empty)

theorem height_pair (h : Valid S) (hf : Filled S) (x y : G) :
    height S x+height S y ≤ height S (x+y) := by
  apply le_sub_iff_add_le.mp
  apply height_le hf
  intro t ht
  apply le_sub_iff_add_le.mpr
  rw [add_comm]
  apply le_sub_iff_add_le.mp
  apply height_le hf
  intro u hu
  apply le_sub_iff_add_le.mpr
  rw [add_comm]
  apply height_upper h hf
  exact h.plus ht hu

theorem height_neg (hm : Maximal Valid S) (hf : Filled S) (x : G) :
    height S (-x)= -height S x := by
  have hh := height_pair hm.1 hf x (-x)
  rw [add_neg_cancel,height_zero hm.1 hf] at hh
  apply le_antisymm (by linarith)
  by_contra! he
  obtain ⟨r,hr,hs⟩ := exists_between (show height S x< -height S (-x) by linarith)
  rcases oriented hm (x,r) with hu|hu
  · exact (not_le.mpr hr) (height_upper hm.1 hf hu)
  have hw : -r≤height S (-x) := height_upper hm.1 hf (show (-x,-r)∈S from hu)
  linarith

theorem height_add (hm : Maximal Valid S) (hf : Filled S) (x y : G) :
    height S (x+y)=height S x+height S y := by
  apply le_antisymm _ (height_pair hm.1 hf x y)
  have hh := height_pair hm.1 hf (-x) (-y)
  rw [height_neg hm hf,height_neg hm hf,← neg_add x y,height_neg hm hf] at hh
  linarith

end AdditiveCost
end
end KSFinal
