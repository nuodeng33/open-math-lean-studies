module

public import Variations.Differentiate

@[expose] public section
namespace MultiplicationBudget.Variations
open Polynomial CutRanks
noncomputable section

open Module Submodule

variable {K : Type} [Field K] {S T U V : Space K} {g : K[X]} {M r t n m : ℕ}

lemma rank_image (S : Space K) (gn : g ≠ 0) :
    finrank K ↥(S.map (LinearMap.mulLeft K g)) = finrank K S := by
  rw [←LinearMap.range_domRestrict]
  exact LinearMap.finrank_range_of_inj (fun x y h =>
    Subtype.ext (mul_right_injective₀ gn (show g*x.val=g*y.val from h)))

lemma image_disjoint (S : Space K) (big : M < g.natDegree) :
    Disjoint (S.map (LinearMap.mulLeft K g)) (low K M) := by
  have gn : g ≠ 0 := fun eq => by rw [eq,natDegree_zero] at big;omega
  apply disjoint_def.mpr
  rintro _ ⟨p,_,rfl⟩ hp
  rw [LinearMap.mulLeft_apply] at hp ⊢
  by_contra nz
  have le := mem_low.mp hp
  rw [natDegree_mul gn (right_ne_zero_of_mul nz)] at le
  omega

lemma isolated (h : Bound T m) (big : M < g.natDegree)
    (le : S.map (LinearMap.mulLeft K g) ≤ T ⊔ low K M) : finrank K S ≤ m := by
  let J := S.map (LinearMap.mulLeft K g)
  have gn : g ≠ 0 := fun eq => by rw [eq,natDegree_zero] at big;omega
  have combined := h.sup (low_bound K M)
  have dis := image_disjoint S big
  have fj := (combined.mono le).finite
  have fl := (low_bound K M).finite
  have eq := finrank_sup_add_finrank_inf_eq J (low K M)
  rw [show J ⊓ low K M = ⊥ from dis.eq_bot,finrank_bot,Nat.add_zero,
    low_dim,show finrank K J = finrank K S from rank_image S gn] at eq
  have cmp := (combined.mono (sup_le le (show low K M ≤ T ⊔ low K M from le_sup_right))).le
  exact Nat.le_of_add_le_add_right (eq.ge.trans cmp)

lemma shifted_inclusion (h : ∀ p ∈ S, g*p ∈ T * low K r ⊔ low K (M+r)) :
    (S*low K r).map (LinearMap.mulLeft K g) ≤ T * low K (2*r) ⊔ low K (M+2*r) := by
  have inc : (T * low K r ⊔ low K (M+r))*low K r ≤ T * low K (2*r) ⊔ low K (M+2*r) := by
    rw [Submodule.sup_mul,mul_assoc,two_mul,←Nat.add_assoc]
    exact sup_le_sup (mul_le_left (low_product ..)) (low_product ..)
  apply Submodule.map_le_iff_le_comap.mpr
  apply Submodule.mul_le.mpr
  intro p hp q hq
  rw [Submodule.mem_comap,LinearMap.mulLeft_apply,←mul_assoc]
  exact inc (mul_mem_mul (h p hp) hq)

theorem rank_comparison (ht : Bound T m) (hs : Long r S n)
    (big : M+2*r < g.natDegree)
    (inc : ∀ p ∈ S, g*p ∈ T * low K r ⊔ low K (M+r)) :
    n*(r+1) ≤ m*(2*r+1) := by
  obtain ⟨x,hx,free⟩ := hs
  have sub : family x ≤ S := Submodule.span_le.mpr (Set.range_subset_iff.mpr hx)
  have he := isolated (ht.mul (low_bound K (2*r))) big
    (shifted_inclusion (S := family x) fun p hp => inc p (sub hp))
  have hf := ((columns x).mul (low_bound K r)).finite
  have lo := free.rank (S := low K r) le_rfl hf le_rfl
  rw [low_dim] at lo
  exact lo.trans he

end
end MultiplicationBudget.Variations
