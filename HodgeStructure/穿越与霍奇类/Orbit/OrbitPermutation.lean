import OrbitHall
import OrbitBridge
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Option

open StructureCompetition SupportChoice Set Filter Topology Module
open scoped InnerProductSpace ComplexConjugate Classical
noncomputable section
namespace OrbitBudget
variable {A J : Type} [Fintype A] [AddCommGroup A] [Fintype J]
abbrev Labels (J : Type) := Option (Option J)
abbrev Class (A : Type) [AddCommGroup A] (J : Type) :=
  {p : Labels J ≃ AddChar A ℂ // p none = 0}


def packChar (f : J → AddChar A ℂ) : AddChar (J → A) ℂ where
  toFun x := ∏ j, f j (x j)
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by simp [AddChar.map_add_eq_mul, Finset.prod_mul_distrib]

omit [Fintype A] in
theorem pack_single (f : J → AddChar A ℂ) (j : J) (x : A) :
    packChar f (Pi.single j x) = f j x := by
  change ∏ i, f i ((Pi.single j x : J → A) i) = f j x
  rw [Finset.prod_eq_single j]
  · simp
  · intro i _ hi
    simp [hi]
  · simp

omit [Fintype A] in
theorem pack_inj : Function.Injective (packChar (A := A) (J := J)) := by
  intro f g he
  funext j
  ext x
  rw [← pack_single f j x,he,pack_single]

omit [Fintype A] in
theorem pack_sub (f g : J → AddChar A ℂ) :
    packChar f - packChar g = packChar (f - g) := by
  ext x
  simp only [packChar, AddChar.sub_apply, Pi.sub_apply, Finset.prod_mul_distrib]
  rfl

theorem pack_onto : Function.Surjective (packChar (A := A) (J := J)) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨pack_inj, by rw [Fintype.card_fun, AddChar.card_eq, AddChar.card_eq, Fintype.card_fun]⟩ |>.surjective

def normalize (f : Labels J ≃ AddChar A ℂ) : Class A J :=
  ⟨f.trans (Equiv.subRight (f none)), by simp⟩

def unshift (f : Class A J) (x : AddChar A ℂ) : Labels J ≃ AddChar A ℂ :=
  f.val.trans (Equiv.addRight x)

theorem card_class (e : Labels J ≃ AddChar A ℂ) :
    Fintype.card (Class A J) = (Fintype.card J + 1).factorial := by
  let E : (Labels J ≃ AddChar A ℂ) ≃ (Class A J × AddChar A ℂ) :=
   { toFun := fun f => (normalize f, f none)
     invFun := fun p => unshift p.1 p.2
     left_inv := by intro f; ext i; simp [normalize, unshift]
     right_inv := by
        rintro ⟨f,x⟩
        apply Prod.ext
        · apply Subtype.ext
          apply Equiv.ext
          intro i
          simp [normalize,unshift,f.property]
        · simp [unshift,f.property] }
  have h := Fintype.card_congr E
  rw [Fintype.card_equiv e,Fintype.card_prod,← Fintype.card_congr e] at h
  simp only [Labels,Fintype.card_option] at h
  rw [Nat.factorial_succ, mul_comm] at h
  exact Nat.eq_of_mul_eq_mul_right (by omega) h.symm


def coord (p : Class A J) (j : J) : AddChar A ℂ :=
  p.val (some (some j)) - p.val (some none)

def freq (p : Class A J) : AddChar (J → A) ℂ := packChar (coord p)

theorem freq_inj : Function.Injective (freq (A := A) (J := J)) := by
  intro p q h
  have hcoord : coord p = coord q := pack_inj h
  let c := p.val (some none) - q.val (some none)
  have hstep (j : Option J) : p.val (some j) - q.val (some j) = c := by
    cases j with
    | none => rfl
    | some j =>
        have hh := congrFun hcoord j
        unfold coord at hh
        dsimp [c]
        rw [sub_eq_sub_iff_sub_eq_sub]
        exact hh
  have hsum : ∑ i, (p.val i - q.val i) = 0 := by
    rw [Finset.sum_sub_distrib, Equiv.sum_comp p.val (fun x => x),
      Equiv.sum_comp q.val (fun x => x), sub_self]
  rw [Fintype.sum_option,p.property,q.property,sub_zero,zero_add] at hsum
  simp_rw [hstep] at hsum
  rw [Finset.sum_const, Finset.card_univ] at hsum
  have hcard : Fintype.card (AddChar A ℂ) • c = 0 := card_nsmul_eq_zero
  rw [← Fintype.card_congr p.val, Fintype.card_option, add_nsmul, one_nsmul,
      hsum, zero_add] at hcard
  apply Subtype.ext
  apply Equiv.ext
  rintro (_|i)
  · rw [p.property,q.property]
  · exact sub_eq_zero.mp ((hstep i).trans hcard)

/-- Nonzero characters indexed by the group of d-2 free coordinates are
differences of permutation characters. Hall's theorem is proved in OrbitHall. -/
theorem freq_covers (e : Labels J ≃ AddChar A ℂ) :
    Covers (freq (A := A) (J := J)) := by
  intro ψ _
  obtain ⟨u,rfl⟩ := pack_onto ψ
  let w : Labels J → AddChar A ℂ := fun i =>
    match i with
    | none => -∑ j, u j
    | some none => 0
    | some (some j) => u j
  have hz : ∑ i, w i = 0 := by simp [Labels,Fintype.sum_option,w]
  obtain ⟨f,g,hfg⟩ := hall_difference e w hz
  refine ⟨normalize f,normalize g,?_⟩
  rw [freq,freq,pack_sub]
  congr 1
  funext j
  have hi : f (some (some j)) - g (some (some j)) = u j := hfg _
  have hp : f (some none) - g (some none) = 0 := hfg _
  simp only [Pi.sub_apply,coord,normalize,Equiv.trans_apply,Equiv.subRight_apply]
  rw [sub_eq_zero.mp hp,← hi]
  abel

end OrbitBudget
