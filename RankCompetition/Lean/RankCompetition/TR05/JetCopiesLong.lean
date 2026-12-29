import RankCompetition.TR05.JetCopiesPair
import RankCompetition.TR05.JetCopiesResult

/-!
Overlapping directions for two long axes. The
dimensions of the remaining axes need not be comparable with each other
or with the selected triple, and there is no rank gap at the top.
-/

set_option autoImplicit false
noncomputable section
open Module Finset NLA.Statements.TR06 NLA.TR06.Segre
open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
open scoped Classical

namespace RankCompetition.TR05.Jet
open Plane Replicate
variable {d r k : ℕ} {n : Fin d → ℕ} {S : Finset (Fin d)}

theorem of_narrow_core (hd : 3 ≤ d) (hn : ∀ j, 2 ≤ n j)
    (hr : 2 ≤ r) (hg : GenericComplexIdentifiable n r)
    (i : Fin d) (hi : ∀ j, n j ≤ n i) (hc : 3 ≤ n i) (hs : 3 ≤ S.card)
    (hh : (∑ j ∈ S, (n j-1))+1 ≤ 3*n i)
    (hm : 16*(n i)^2 ≤ ∏ j ∈ S, n j) (p : Entry n)
    (h : ExistsAt p S ((∏ j ∈ S, n j)/((∑ j ∈ S, (n j-1))+1)) k)
    (hk : k ≤ n i) (hw : 2*((∑ j ∈ S, (n j-1))+1) ≤ 5*n i) :
    InfiniteMean n r ∧ FiniteAngularMean n r := by
  by_cases ht : (∑ j ∈ Sᶜ, (n j-1)) ≤ n i
  · have h₁ : 1 ≤ ∑ j ∈ S, (n j-1) := by
      obtain ⟨j,hj⟩ := card_pos.mp (show 0 < S.card by omega)
      exact (show 1 ≤ n j-1 by have := hn j;omega).trans
        (single_le_sum (f:=fun j => n j-1) (fun _ _ => Nat.zero_le _) hj)
    have hb : (1+∑ j, (n j-1))*((∑ j, (n j-1))+k) ≤ ∏ j ∈ S, n j := by
      rw [← sum_add_sum_compl S (fun j => n j-1)]
      apply le_trans _ hm
      set w := ∑ j ∈ S, (n j-1)
      set v := ∑ j ∈ Sᶜ, (n j-1)
      have h₁ := Nat.mul_le_mul (show 2*(1+(w+v)) ≤ 7*n i by omega)
        (show 2*(w+v+k) ≤ 9*n i by omega)
      nlinarith only [h₁,Nat.zero_le ((n i)^2)]
    obtain ⟨_,_,hle,I,U,b,hb,rfl,_,h',hf⟩ :=
      Replicate.extend hn h h₁ (ambient hd hn hr hg) hb
    exact of_frame p hd hn hr hg hb hle h' hf
  have hu : S ≠ univ := by rintro rfl;simp at ht
  have hc' := card_lt_card (ssubset_univ_iff.mpr hu)
  rw [card_univ,Fintype.card_fin] at hc'
  exact of_square_bound (by omega) hn hr hg i hi
    (big_product hn i hi hc hh (by omega) hm)

/-- Two large axes with bounded difference. There is no upper bound on
their common scale, no restriction on the order, and no loss at the
largest admissible rank. -/
theorem long_pair (hd : 3 ≤ d) (hn : ∀ j, 2 ≤ n j)
    (hr : 2 ≤ r) (hg : GenericComplexIdentifiable n r)
    (x y z : Fin d) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (hxy : 8*n x ≤ n y) (hyz : n y ≤ n z) (hz : ∀ j, n j ≤ n z)
    (hnear : n z+18 ≤ n y+n x) (hl : 160 ≤ n y) :
    InfiniteMean n r ∧ FiniteAngularMean n r := by
  let A : Finset (Fin d) := {y,z,x}
  let B : Three A := ⟨⟨y,by simp [A]⟩,⟨z,by simp [A]⟩,⟨x,by simp [A]⟩,
    fun he => yz (congrArg Subtype.val he),fun he => xy.symm (congrArg Subtype.val he),
    fun he => xz.symm (congrArg Subtype.val he),by
      ext j
      simp only [mem_univ,mem_insert,mem_singleton,Subtype.ext_iff,true_iff]
      exact (show j.val = y ∨ j.val = z ∨ j.val = x from
        by simpa only [A,mem_insert,mem_singleton] using j.property)⟩
  let p : Entry n := fun i => ⟨0,by have := hn i;omega⟩
  obtain ⟨hm,h⟩ := Replicate.two_long p hn B hxy hyz hnear hl
  have ht : (∑ j ∈ A, (n j-1)) = (n y-1)+(n z-1)+(n x-1) :=
    (MaxAxis.three_dims n B).1
  refine of_narrow_core hd hn hr hg z hz (by omega) ?_ (by omega) hm p h ?_ (by omega)
  · simp [A,xy.symm,xz.symm,yz]
  change 2*n x ≤ n z
  omega

end RankCompetition.TR05.Jet
