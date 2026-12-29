import RankCompetition.TR05.JetCopiesTriple
import RankCompetition.TR05.JetMaximum

/-!
A uniform extension from a three-axis format to arbitrary orders. The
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
variable {d r : ℕ} {n : Fin d → ℕ} {S : Finset (Fin d)}

theorem of_square_bound (hd : 4 ≤ d) (hn : ∀ j, 2 ≤ n j)
    (hr : 2 ≤ r) (hg : GenericComplexIdentifiable n r)
    (i : Fin d) (hi : ∀ j, n j ≤ n i)
    (hb : (1+∑ j, (n j-1))^2*n i ≤ ∏ j, n j) :
    InfiniteMean n r ∧ FiniteAngularMean n r := by
  apply largest_range hd hn hr hg i hi
  right; right; right; left
  have ha := hn i
  have he : n i + heightAt n i = 1 + ∑ j, (n j-1) := by
    unfold heightAt
    rw [← add_sum_erase _ _ (mem_univ i)]
    omega
  have h₁ : (n i + heightAt n i)^2 ≤ sizeAt n i := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < n i)
    rw [he,mul_comm (sizeAt _ _),sizeAt,mul_prod_erase _ _ (mem_univ i)]
    exact hb
  rw [sq] at h₁
  exact (Nat.mul_le_mul (by omega) (by omega)).trans h₁

theorem of_large_core (hd : 3 ≤ d) (hn : ∀ j, 2 ≤ n j)
    (hr : 2 ≤ r) (hg : GenericComplexIdentifiable n r)
    (i : Fin d) (hi : ∀ j, n j ≤ n i) (hc : 3 ≤ n i) (hs : 3 ≤ S.card)
    (hh : (∑ j ∈ S, (n j-1))+1 ≤ 3*n i)
    (hm : 24*(n i)^2 ≤ ∏ j ∈ S, n j) (p : Entry n)
    (h : ExistsAt p S ((∏ j ∈ S, n j)/((∑ j ∈ S, (n j-1))+1)) (2*n i)) :
    InfiniteMean n r ∧ FiniteAngularMean n r := by
  by_cases ht : (∑ j ∈ Sᶜ, (n j-1)) ≤ n i
  · have h₁ : 1 ≤ ∑ j ∈ S, (n j-1) := by
      obtain ⟨j,hj⟩ := card_pos.mp (show 0 < S.card by omega)
      exact (show 1 ≤ n j-1 by have := hn j;omega).trans
        (single_le_sum (f:=fun j => n j-1) (fun _ _ => Nat.zero_le _) hj)
    obtain ⟨_,_,hle,I,U,b,hb,rfl,_,h',hf⟩ :=
      Replicate.extend hn h h₁ (ambient hd hn hr hg) (Replicate.room i hh ht hm)
    exact of_frame p hd hn hr hg hb hle h' hf
  have hu : S ≠ univ := by rintro rfl;simp at ht
  have hc' := card_lt_card (ssubset_univ_iff.mpr hu)
  rw [card_univ,Fintype.card_fin] at hc'
  exact of_square_bound (by omega) hn hr hg i hi
    (big_product hn i hi hc hh (by omega) ((Nat.mul_le_mul_right _ (by decide : 16 ≤ 24)).trans hm))


/-- No assumption on the dimensions outside the triple beyond maximality of its last axis. -/
theorem comparable_all (hd : 3 ≤ d) (hn : ∀ j, 2 ≤ n j)
    (hr : 2 ≤ r) (hg : GenericComplexIdentifiable n r)
    (x y z : Fin d) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (hx : n x ≤ n y) (hy : n y ≤ n z) (hz : ∀ j, n j ≤ n z)
    (hw : let a := n x; let b := n y; let c := n z
          4*(a+b-2) ≤ (a*b*c/(a+b+c-2)/c-2)^2) :
    InfiniteMean n r ∧ FiniteAngularMean n r := by
  by_cases ht : n z ≤ 4
  · exact four_all hd hn hr hg (fun j => (hz j).trans ht)
  let A : Finset (Fin d) := {x,y,z}
  let B : Three A := ⟨⟨x,by simp [A]⟩,⟨y,by simp [A]⟩,⟨z,by simp [A]⟩,
    fun he => xy (congrArg Subtype.val he),fun he => xz (congrArg Subtype.val he),
    fun he => yz (congrArg Subtype.val he),by
      ext j
      simp only [mem_univ,mem_insert,mem_singleton,Subtype.ext_iff,true_iff]
      exact (show j.val = x ∨ j.val = y ∨ j.val = z from
        by simpa only [A,mem_insert,mem_singleton] using j.property)⟩
  let p : Entry n := fun i => ⟨0,by have := hn i;omega⟩
  obtain ⟨hm,h⟩ := Replicate.core p hn B hx hy hw
  refine of_large_core hd hn hr hg z hz (by omega) ?_ ?_ hm p h
  · simp [A,xy,xz,yz]
  rw [(MaxAxis.three_dims n B).1]
  change (n x-1)+(n y-1)+(n z-1)+1 ≤ 3*n z
  omega

/-- All orders, and all admissible ranks, with a division-free size test. -/
theorem three_largest (hd : 3 ≤ d) (hn : ∀ j, 2 ≤ n j)
    (hr : 2 ≤ r) (hg : GenericComplexIdentifiable n r)
    (x y z : Fin d) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (hx : n x ≤ n y) (hy : n y ≤ n z) (hz : ∀ j, n j ≤ n z)
    (hw : 100*(n z)^2 ≤ (n x)^2*n y) :
    InfiniteMean n r ∧ FiniteAngularMean n r :=
  comparable_all hd hn hr hg x y z xy xz yz hx hy hz (Duo.range (hn x) hx hy hw)

end RankCompetition.TR05.Jet
