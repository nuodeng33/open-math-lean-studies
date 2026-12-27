module

public import RankCompetition.NR01.TransferNineKernel

/-! A slope chart can be chosen simultaneously for all
labels. No nonzero relation in this chart is supported
on the zero coordinates of a simple vertex. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset RankCompetition.NR01.Odd.Slice
open scoped Classical

namespace RankCompetition.NR01.Odd.Nine

variable {W : Submodule ℝ Vector} {b x y : Vector} {l : Label}

structure Chart (W : Submodule ℝ Vector) (b : Vector) (l : Label) where
  x : Vector
  y : Vector
  hx : Relation W b l x
  hy : Relation W b l y
  support : ∀ i, x i = 0 → y i = 0
  independent : ∀ t : ℝ, y+t • x ≠ 0

theorem chart_exists (b : Vector) (l : Label) (hd : finrank ℝ W = 5) :
    Nonempty (Chart W b l) := by
  obtain ⟨x,y,hx,hy,hny,hh⟩ := relations b l hd
  obtain ⟨c,hc⟩ := Infinite.exists_notMem_finset (univ.image fun i => -x i / y i)
  refine ⟨⟨x+c • y,y,hx.combine hy c,hy,?_,?_⟩⟩
  · intro i hi
    by_contra hn
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hi
    exact hc (mem_image.mpr ⟨i,mem_univ _,(div_eq_iff hn).mpr (by linarith)⟩)
  intro t ht
  by_cases h : t = 0
  · exact hny (by simpa [h] using ht)
  apply hh (t⁻¹+c)
  ext i
  have he := congrFun ht i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at he ⊢
  field_simp
  linear_combination he

lemma Relation.simple {v : Points W b} (hx : Relation W b l x)
    (hs : BasisSet W (active v.val)) (h : ∀ i ∉ active v.val, x i = 0) : x = 0 := by
  ext i
  by_cases hi : i ∈ active v.val
  · obtain ⟨z,hz⟩ := hs.2 (evalOn Label (active v.val) (Pi.single i (1:ℝ)))
    have hh := hx.2.2 z.val z.property
    rw [weight_apply,sum_eq_single_of_mem i (mem_univ _)] at hh
    · have he : z.val i = 1 := by
        have hu : z.val i = (Pi.single i (1:ℝ) : Vector) i := congrFun hz ⟨i,hi⟩
        simpa using hu
      rw [he,mul_one] at hh
      exact hh
    intro j _ hne
    by_cases hj : j ∈ active v.val
    · have he : z.val j = (Pi.single i (1:ℝ) : Vector) j := congrFun hz ⟨j,hj⟩
      simp [he,hne]
    rw [h j hj,zero_mul]
  exact h i hi

variable (C : Chart W b l)

def Chart.slope (i : Label) := C.y i / C.x i

lemma Chart.scale (i : Label) : C.slope i*C.x i = C.y i := by
  by_cases h : C.x i = 0
  · rw [h,mul_zero,C.support i h]
  exact div_mul_cancel₀ _ h

end RankCompetition.NR01.Odd.Nine
