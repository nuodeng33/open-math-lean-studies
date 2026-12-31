import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/- Signed permutation orbits of bounded observations. -/
namespace SymCost

open Finset

abbrev Vec (n : ℕ) := Fin n → ℚ

variable {n : ℕ}

def fibre (x : Vec n) (v : ℚ) : Finset (Fin n) := univ.filter (fun i => x i = v)

@[simp] theorem mem_fibre {x : Vec n} {v : ℚ} {i : Fin n} : i ∈ fibre x v ↔ x i = v := by
  simp [fibre]

def HasPerms (x : Vec n) (S : Finset (Vec n)) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), x ∘ σ ∈ S

def HasSigns (x : Vec n) (S : Finset (Vec n)) : Prop :=
  HasPerms x S ∧ HasPerms (-x) S

def Single (x : Vec n) : Prop := ∃ (b : ℚ) (i : Fin n), ∀ j, j ≠ i → x j = b

def cut (n : ℕ) :=
  min (n * (n - 1)) (if n % 2 = 0 then n.choose (n / 2) else n * (n - 1))

theorem fibre_perm (x : Vec n) (v : ℚ) (σ : Equiv.Perm (Fin n)) :
    (fibre (x ∘ σ) v).map σ.toEmbedding = fibre x v := by
  ext i
  rw [mem_fibre, mem_map]
  exact ⟨fun ⟨j,h,e⟩ => (congrArg x e.symm).trans (mem_fibre (x := x ∘ σ) (i := j) |>.mp h),
    fun h => ⟨σ.symm i, by simp [h], σ.apply_symm_apply i⟩⟩

theorem fibre_size (x : Vec n) (v : ℚ) (σ : Equiv.Perm (Fin n)) :
    #(fibre (x ∘ σ) v) = #(fibre x v) := by
  rw [← fibre_perm x v σ, card_map]

theorem fibre_transport {x : Vec n} {v : ℚ} {a : Finset (Fin n)} {σ : Equiv.Perm (Fin n)}
    (h : #a = #(fibre x v)) (hs : ∀ i ∈ a, σ i ∈ fibre x v) :
    fibre (x ∘ σ) v = a := by
  symm
  apply eq_of_subset_of_card_le
  · intro i hi
    exact mem_fibre.mpr (mem_fibre (x := x) (i := σ i) |>.mp (hs i hi))
  · rw [fibre_size, h]

def combine {a b : Finset (Fin n)} : (a ⊕ b) → Fin n := Sum.elim Subtype.val Subtype.val

theorem combine_injective {a b : Finset (Fin n)} (hd : Disjoint a b) :
    Function.Injective (@combine n a b) := by
  rintro (x|x) (y|y) he
  · exact congrArg Sum.inl (Subtype.ext he)
  · exact (disjoint_iff_ne.mp hd _ x.2 _ y.2 he).elim
  · exact (disjoint_iff_ne.mp hd.symm _ x.2 _ y.2 he).elim
  · exact congrArg Sum.inr (Subtype.ext he)

theorem joint_placement {x : Vec n} {v w : ℚ} (hvw : v ≠ w)
    {a b : Finset (Fin n)} (h : Disjoint a b)
    (ha : #a = #(fibre x v)) (hb : #b = #(fibre x w)) :
    ∃ σ : Equiv.Perm (Fin n), fibre (x ∘ σ) v = a ∧ fibre (x ∘ σ) w = b := by
  have hd : Disjoint (fibre x v) (fibre x w) := by
    apply disjoint_left.mpr
    intro i hi hj
    exact hvw ((mem_fibre.mp hi).symm.trans (mem_fibre.mp hj))
  let e := Equiv.sumCongr (equivOfCardEq ha) (equivOfCardEq hb)
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair combine (combine ∘ e)
    (combine_injective h) ((combine_injective hd).comp e.injective)
  refine ⟨σ, fibre_transport ha ?_, fibre_transport hb ?_⟩
  · intro i hi
    change σ (combine (.inl (⟨i,hi⟩ : a) : a ⊕ b)) ∈ _
    rw [hσ]
    exact ((equivOfCardEq ha) ⟨i,hi⟩).property
  · intro i hi
    change σ (combine (.inr (⟨i,hi⟩ : b) : a ⊕ b)) ∈ _
    rw [hσ]
    exact ((equivOfCardEq hb) ⟨i,hi⟩).property

theorem perms_card {x : Vec n} {S : Finset (Vec n)} (hs : HasPerms x S) (v : ℚ) :
    n.choose (#(fibre x v)) ≤ #S := by
  have h : #((univ : Finset (Fin n)).powersetCard (#(fibre x v))) ≤ #S := by
    apply card_le_card_of_surjOn (fun y => fibre y v)
    intro a ha
    have hac := (mem_powersetCard.mp ha).2
    obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_map_finset_eq a _ hac
    refine ⟨_,hs σ, fibre_transport hac ?_⟩
    intro i hi
    rw [← hσ]
    exact mem_map.mpr ⟨i,hi,rfl⟩
  simpa using h

theorem two_cards {x : Vec n} {S : Finset (Vec n)} (hs : HasPerms x S)
    {v w : ℚ} (hvw : v ≠ w) :
    n.choose (#(fibre x v)) * (n - #(fibre x v)).choose (#(fibre x w)) ≤ #S := by
  let F := (univ : Finset (Fin n)).powersetCard (#(fibre x v))
  let G := fun y : Vec n => fibre y v
  have h (a : Finset (Fin n)) (ha : a ∈ F) :
      (n - #(fibre x v)).choose (#(fibre x w)) ≤ #(S.filter fun y => G y = a) := by
    have hac := (mem_powersetCard.mp ha).2
    have hc : #(((univ : Finset (Fin n)) \ a).powersetCard (#(fibre x w)))
        ≤ #(S.filter fun y => G y = a) := by
      apply card_le_card_of_surjOn (fun y => fibre y w)
      intro b hb
      obtain ⟨hsub,hbc⟩ := mem_powersetCard.mp hb
      have hd : Disjoint a b := disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp (hsub hj)).2 hi
      obtain ⟨σ,h1,h2⟩ := joint_placement hvw hd hac hbc
      exact ⟨_, mem_filter.mpr ⟨hs σ,h1⟩,h2⟩
    rw [card_powersetCard, card_sdiff_of_subset (subset_univ a), hac, card_univ, Fintype.card_fin] at hc
    exact hc
  have bound := (sum_le_sum h).trans ((sum_card_fiberwise_eq_card_filter S F G).le.trans
    (card_filter_le _ _))
  simpa [F] using bound

end SymCost
