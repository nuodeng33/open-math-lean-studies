module

public import RankCompetition.NR01.TransferNineClean

/-! Fixing one label leaves two independent linear relations
on the remaining labels. The relations exist for any
simple five-dimensional slice, including a translation. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset RankCompetition.NR01.Odd.Slice
open scoped Classical

namespace RankCompetition.NR01.Odd.Nine

abbrev Label := Fin 9
abbrev Vector := Label → ℝ

def Relation (W : Submodule ℝ Vector) (b : Vector) (l : Label) (x : Vector) :=
  x l = 0 ∧ weight x b = 0 ∧ ∀ z ∈ W, weight x z = 0

variable {W : Submodule ℝ Vector} {b x y : Vector} {l : Label}

lemma Relation.atVertex (hx : Relation W b l x) (v : Points W b) : weight x v.val = 0 := by
  have h := hx.2.2 _ v.property.1.1
  rw [map_sub,hx.2.1,sub_zero] at h
  exact h

lemma Relation.combine (hx : Relation W b l x) (hy : Relation W b l y) (t : ℝ) :
    Relation W b l (x+t • y) := by
  have he (z : Vector) : weight (x+t • y) z = weight x z + t*weight y z := by
    simp only [weight_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,
      mul_assoc,sum_add_distrib,← mul_sum]
  refine ⟨by simp [hx.1,hy.1],by simp [he,hx.2.1,hy.2.1],?_⟩
  exact fun z hz => by simp [he,hx.2.2 z hz,hy.2.2 z hz]

lemma relations (b : Vector) (l : Label) (hd : finrank ℝ W = 5) :
    ∃ x y : Vector, Relation W b l x ∧ Relation W b l y ∧ y ≠ 0 ∧ ∀ t : ℝ, x+t • y ≠ 0 := by
  let U := Fin (finrank ℝ W)
  let B := Module.finBasis ℝ W
  let f : Vector →ₗ[ℝ] ((U → ℝ) × ℝ × ℝ) :=
    (LinearMap.pi fun i => weight (B i).val).prod ((weight b).prod (LinearMap.proj l))
  have dim : 2 ≤ finrank ℝ f.ker := by
    have hh := f.finrank_range_add_finrank_ker
    have hu := f.range.finrank_le
    have hr : finrank ℝ ((U → ℝ) × ℝ × ℝ) = 7 := by
      unfold U
      rw [finrank_prod,finrank_prod,finrank_pi,Fintype.card_fin,finrank_self,hd]
    have hs : finrank ℝ Vector = 9 := by rw [finrank_pi,Fintype.card_fin]
    rw [hr] at hu
    rw [hs] at hh
    omega
  have rel (v : f.ker) : Relation W b l v.val := by
    have hv : (fun i => weight (B i).val v.val) = 0 := congrArg Prod.fst v.property
    have hb : weight b v.val = 0 := congrArg (fun p => p.2.1) v.property
    refine ⟨congrArg (fun p => p.2.2) v.property,by simpa [weight_apply,mul_comm] using hb,?_⟩
    have hh (i : U) : weight v.val (B i).val = 0 := by
      simpa [weight_apply,mul_comm] using congrFun hv i
    intro z hz
    have he : ∑ i, B.repr (⟨z,hz⟩ : W) i • (B i).val = z := by
      have h := congrArg W.subtype (B.sum_repr (⟨z,hz⟩ : W))
      rw [map_sum] at h
      simp only [map_smul] at h
      exact h
    rw [← he,map_sum]
    exact sum_eq_zero fun i _ => by rw [map_smul,hh,smul_zero]
  let D := Module.finBasis ℝ f.ker
  let g : Fin 2 → Fin (finrank ℝ f.ker) := Fin.castLE dim
  have hh : LinearIndependent ℝ (D ∘ g) :=
    D.linearIndependent.comp _ (fun _ _ h => Fin.ext (congrArg (@Fin.val (finrank ℝ f.ker)) h))
  let x := D (g 0)
  let y := D (g 1)
  refine ⟨x.val,y.val,rel x,rel y,fun he => (linearIndependent_fin2.mp hh).1 (Subtype.ext he),fun t he => ?_⟩
  have he' : x+t • y = 0 := Subtype.ext he
  exact (linearIndependent_fin2.mp hh).2 (-t) (by
    change (-t) • y = x
    exact (neg_smul t y).trans (eq_neg_of_add_eq_zero_left he').symm)


end RankCompetition.NR01.Odd.Nine
