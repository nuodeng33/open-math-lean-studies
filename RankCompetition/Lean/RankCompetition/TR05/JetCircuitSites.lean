module

public import RankCompetition.TR05.JetCircuitStocks

/-!
Selecting individual cells and rectangular portions of a grid.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

open RankCompetition.TR05.Group
namespace Circuit
open Polynomial
variable {I A B : Type} {s d r : ℕ}

def Distinct (x : ℕ → A) (s : ℕ) : Prop := ∀ i < s, ∀ j < s, x i = x j → i = j

def band (x : ℕ → A) (s : ℕ) (a : A) : Prop := ∃ i < s, x i = a

def rect (x : ℕ → A) (y : ℕ → B) (k l : ℕ) : Region A B :=
  fun a b => band x k a ∧ band y l b

variable {x : ℕ → A} {y : ℕ → B} {k l : ℕ}

theorem Distinct.down (h : Distinct x s) (h' : k ≤ s) : Distinct x k :=
  fun i hi j hj => h i (hi.trans_le h') j (hj.trans_le h')

theorem band_card [Fintype A] (h : Distinct x s) : Fintype.card {a // band x s a} = s := by
  let f : Fin s → {a // band x s a} := fun i => ⟨x i.val,i.val,i.isLt,rfl⟩
  have h₁ : Function.Injective f :=
    fun i j he => Fin.ext (h i i.isLt j j.isLt (congrArg Subtype.val he))
  have h₂ : Function.Surjective f := by
    rintro ⟨a,i,hi,hx⟩
    exact ⟨⟨i,hi⟩,Subtype.ext hx⟩
  exact (Fintype.card_congr (Equiv.ofBijective f ⟨h₁,h₂⟩)).symm.trans (Fintype.card_fin s)

theorem smaller {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (W : Submodule ℝ V) (hk : k ≤ finrank ℝ W) :
    ∃ U : Submodule ℝ V, U ≤ W ∧ finrank ℝ U = k := by
  let e := Fin.castLEEmb hk
  let z (j : Fin k) := (finBasis ℝ W) (e j)
  have hi : LinearIndependent ℝ z := (finBasis ℝ W).linearIndependent.comp e e.injective
  let v (j : Fin k) : V := z j
  have hv := hi.map' W.subtype (LinearMap.ker_eq_bot.mpr W.subtype_injective)
  refine ⟨Submodule.span ℝ (Set.range v),Submodule.span_le.mpr ?_,?_⟩
  · rintro _ ⟨i,rfl⟩;exact (z i).property
  exact (finrank_span_eq_card (show LinearIndependent ℝ v from hv)).trans (Fintype.card_fin _)

variable [Fintype A] [Fintype B] {W : Space A B}

theorem rect_rank (hx : Distinct x k) (hy : Distinct y l)
    (hw : ∀ i < k, ∀ j < l, unitCell (x i) (y j) ∈ W) :
    Stock W (k*l) (rect x y k l) := by
  have e : {p : A × B // rect x y k l p.1 p.2} ≃
      {a // band x k a} × {b // band y l b} :=
    ⟨fun p => (⟨_,p.property.1⟩,⟨_,p.property.2⟩), fun p => ⟨(p.1,p.2),p.1.property,p.2.property⟩,
      fun _ => rfl,fun _ => rfl⟩
  have he := (Fintype.card_congr e).trans (Fintype.card_prod ..)
  rw [band_card hx,band_card hy] at he
  rw [← he]
  apply cell_rank
  rintro _ _ ⟨⟨i,hi,rfl⟩,j,hj,rfl⟩
  exact hw i hi j hj

def onGrid (P : Region A B) : Space A B where
  carrier := {v | ∀ a b, ¬ P a b → v (a,b) = 0}
  zero_mem' := fun _ _ _ => rfl
  add_mem' := fun hx hy a b hn => by rw [Pi.add_apply,hx a b hn,hy a b hn,add_zero]
  smul_mem' := fun _ _ h a b hn => by rw [Pi.smul_apply,h a b hn,smul_zero]

omit [Fintype A] [Fintype B] in
theorem cell_on {a b} {R : Region A B} (h : R a b) : unitCell a b ∈ onGrid R := by
  intro i j hn
  exact Pi.single_eq_of_ne (show (i,j) ≠ (a,b) from fun he => hn (by cases he;exact h)) _

theorem of_grid {P : Region A B} (h : k ≤ finrank ℝ ↥(W ⊓ onGrid P)) : Stock W k P := by
  obtain ⟨U,hu,hk⟩ := smaller _ h
  exact ⟨U,hu.trans inf_le_left,hk,fun _ hx => (hu hx).2⟩

end Circuit

end RankCompetition.TR05.Jet
