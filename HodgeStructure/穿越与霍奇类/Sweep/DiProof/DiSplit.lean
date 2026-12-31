import DiBound
import DiMinimal

/-! The external set can be short by three positions. Oddness is
encoded by the unique order-two element of the doubled cyclic group. -/
namespace DiSplit
open Finset DiFlow DiHalf DiMinimal DiBound
variable {d : ℕ} [NeZero (2*d)] {I : Type*}
  {E F : Finset I} {w : I → ZMod (2*d)}

theorem sumParity (hd : Odd d) (A : Finset I) (hu : ∀ i ∈ A, IsUnit (w i)) :
    ZMod.castHom (Nat.dvd_mul_right 2 d) (ZMod 2) (∑ i ∈ A, w i) = A.card := by
  let f := ZMod.castHom (Nat.dvd_mul_right 2 d) (ZMod 2)
  have hd' : (d : ZMod 2) = 1 := by
    rw [← Nat.cast_one (R:=ZMod 2),ZMod.natCast_eq_natCast_iff]
    exact Nat.odd_iff.mp hd
  have ha : ∀ i ∈ A, f (w i) = 1 := by
    intro i hi
    have hh := congrArg f (halfMul (hu i hi))
    rw [map_mul,map_natCast,hd',one_mul] at hh
    exact hh
  change f _ = _
  rw [map_sum,sum_congr rfl ha,sum_const,nsmul_eq_mul,mul_one]

theorem zeroEven (hd : Odd d) (hu : ∀ i ∈ E, IsUnit (w i))
    (hs : ∑ i ∈ E, w i = 0) : E.card % 2 = 0 := by
  have hh := sumParity hd E hu
  rw [hs,map_zero] at hh
  exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp hh.symm)

theorem halfOdd (hd : Odd d) (hu : ∀ i ∈ E, IsUnit (w i))
    (hs : ∑ i ∈ E, w i = d) : E.card % 2 = 1 := by
  have hh := sumParity hd E hu
  rw [hs,map_natCast,ZMod.natCast_eq_natCast_iff] at hh
  exact (show d % 2 = E.card % 2 from hh).symm.trans (Nat.odd_iff.mp hd)

theorem meet (d : ℕ) [NeZero (2*d)] (S T : Finset (ZMod (2*d)))
    (h : 2*d < S.card + T.card) : ∃ x ∈ S, d - x ∈ T := by
  let Q := S.image fun x => (d : ZMod (2*d)) - x
  have hq : Q.card = S.card :=
    card_image_of_injective _ (fun _ _ e => sub_right_inj.mp e)
  by_contra! hh
  have hd : Disjoint Q T := by
    apply disjoint_left.mpr
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact hh _ hx
  have hm := card_le_univ (Q ∪ T)
  rw [card_union_of_disjoint hd,hq,ZMod.card] at hm
  omega

theorem firstHalf (E F : Finset I) (hu : ∀ i ∈ E, IsUnit (w i))
    (hv : ∀ i ∈ F, IsUnit (w i))
    (atomE : atom w E) (lo : 4 ≤ E.card) (hi : E.card ≤ d)
    (avail : 2*d ≤ F.card + E.card + 3) :
    ∃ A ⊆ E, ∃ B ⊆ F, B.card ≤ d-E.card+1 ∧
       (∑ i ∈ A, w i) + (∑ i ∈ B, w i) = d := by
  classical
  have he := many atomE hu (card_pos.mp (by omega)) hi
  have hf := short w F (b:=d-E.card+1) hv (by omega) (by omega) (by omega)
  obtain ⟨x,hx,hx'⟩ := meet d (sums w E) (sym (lim w F (d-E.card+1))) (by omega)
  obtain ⟨A,ha,rfl⟩ := memSums.mp hx
  rcases mem_union.mp hx' with hpos|hneg
  · obtain ⟨B,hb,sz,eq⟩ := memLim.mp hpos
    exact ⟨A,ha,B,hb,sz,by rw [eq,add_sub_cancel]⟩
  · obtain ⟨y,hy,hy'⟩ := mem_image.mp hneg
    obtain ⟨B,hb,sz,eq⟩ := memLim.mp hy
    refine ⟨E \ A,sdiff_subset,B,hb,sz,?_⟩
    have heq : ∑ i ∈ E \ A, w i = -(∑ i ∈ A, w i) :=
      eq_neg_of_add_eq_zero_left ((sum_sdiff ha).trans atomE.1)
    have hd : -(d : ZMod (2*d)) = d :=
      (eq_neg_of_add_eq_zero_left halfTwice).symm
    have ey : y = -((d : ZMod (2*d)) - ∑ i ∈ A, w i) :=
      by rw [← hy',neg_neg]
    rw [heq,eq,ey]
    exact Eq.trans (by abel) hd

theorem separate (hd : Odd d) (E F : Finset I)
    (hu : ∀ i ∈ E, IsUnit (w i)) (hv : ∀ i ∈ F, IsUnit (w i))
    (atomE : atom w E) (lo : 4 ≤ E.card) (hi : E.card ≤ d)
    (avail : 2*d ≤ F.card + E.card + 3) :
    ∃ A ⊆ E, ∃ B ⊆ F, A.card+B.card ≤ d ∧ E.card-A.card+B.card ≤ d ∧
       (∑ i ∈ A, w i) + (∑ i ∈ B, w i) = d := by
  obtain ⟨A,ha,B,hb,sz,eq⟩ := firstHalf E F hu hv atomE lo hi avail
  have pr : A.card ≤ E.card := card_le_card ha
  have eE := zeroEven hd hu atomE.1
  have hd' := Nat.odd_iff.mp hd
  by_cases eq0 : A = ∅
  · subst A
    rw [sum_empty,zero_add] at eq
    have h := halfOdd hd (fun i hi => hv _ (hb hi)) eq
    exact ⟨∅,empty_subset _,B,hb,by simp;omega,by simp;omega,by simp [eq]⟩
  by_cases eqE : A = E
  · subst A
    rw [atomE.1,zero_add] at eq
    have h := halfOdd hd (fun i hi => hv _ (hb hi)) eq
    exact ⟨E,Subset.rfl,B,hb,by omega,by omega,by rw [atomE.1,zero_add,eq]⟩
  have hpos := card_pos.mpr (ne_empty_iff_nonempty.mp eq0)
  have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨ha,eqE⟩)
  exact ⟨A,ha,B,hb,by omega,by omega,eq⟩

end DiSplit
