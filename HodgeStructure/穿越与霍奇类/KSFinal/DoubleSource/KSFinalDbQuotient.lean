import KSFinalDbCenter
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement

namespace KSFinal
namespace DoubleSource

open HodgeWidth UniversalSource AnySource

variable {ι κ : Type*}

def null (g : ι → κ) (Y : Set (Vec ι)) (p : Paired Y) : AddSubgroup (Vec ι) where
  carrier := {x | ∃ y, Reach Y y ∧ Central g (x-y)}
  zero_mem' := ⟨0,⟨0,Word.nil⟩,fun _ _ _ => rfl⟩
  add_mem' := by
    rintro x y ⟨a,ha,ca⟩ ⟨b,hb,cb⟩
    refine ⟨a+b,ha.plus hb,?_⟩
    rw [add_sub_add_comm]
    intro i j m
    simp only [Pi.add_apply,ca i j m,cb i j m]
  neg_mem' := by
    rintro x ⟨y,hy,c⟩
    refine ⟨-y,hy.neg p,?_⟩
    rw [neg_sub_neg,← neg_sub]
    intro i j m
    exact congrArg Neg.neg (c i j m)

abbrev Residue (g : ι → κ) (Y : Set (Vec ι)) (p : Paired Y) :=
  Vec ι ⧸ null g Y p

def residue (g : ι → κ) (Y : Set (Vec ι)) (p : Paired Y) :
    Vec ι →+ Residue g Y p := QuotientAddGroup.mk' _

theorem exactness [Finite ι] {g : ι → κ} {Y : Set (Vec ι)}
    (p : Paired Y) (s : Signs Y) (h : Rich g Y) {x : Vec ι} (u : Pure x) :
    residue g Y p x = 0 ↔ Reach Y x := by
  change QuotientAddGroup.mk (s := null g Y p) x = 0 ↔ _
  rw [QuotientAddGroup.eq_zero_iff]
  constructor
  · rintro ⟨y,r,c⟩
    exact remove_center h s u r c
  intro r
  exact ⟨x,r,by rw [sub_self]; exact fun _ _ _ => rfl⟩

variable {F G : Type*} [AddCommGroup F] [AddCommGroup G]

theorem small_image [Finite F] (q : F →+ G) (small : Nat.card F ≤ 4)
    (nz : ∃ h, h ≠ 0 ∧ q h = 0) (x : F) : (2:ℕ) • q x = 0 := by
  obtain ⟨h,n,e⟩ := nz
  have nt : Nontrivial q.ker := ⟨⟨⟨h,e⟩,0,fun a => n (congrArg Subtype.val a)⟩⟩
  have kn : 2 ≤ Nat.card q.ker := Finite.one_lt_card_iff_nontrivial.mpr nt
  have c : Nat.card q.range ≤ 2 := by
    have := (Nat.mul_le_mul_right (Nat.card q.range) kn).trans
      ((AddSubgroup.card_ker_mul_card_range q).le.trans small)
    omega
  let _ : Finite q.range := Set.finite_range q
  let y : q.range := ⟨q x,x,rfl⟩
  have aux : (2 : ℕ) • y = 0 := by
    rcases lt_or_eq_of_le c with small'|eq
    · have _ : Subsingleton q.range := Finite.card_le_one_iff_subsingleton.mp (by omega)
      exact Subsingleton.elim _ _
    rw [← eq]
    exact card_nsmul_eq_zero'
  exact congrArg (fun v : q.range => v.val) aux

theorem cyclic_image (q : F →+ G) (h : F) (e : q h = 0)
    (all : ∀ x, ∃ k : ℤ, x = k • h) (x : F) : q x = 0 := by
  obtain ⟨k,rfl⟩ := all x
  rw [map_zsmul,e,smul_zero]

end DoubleSource
end KSFinal
