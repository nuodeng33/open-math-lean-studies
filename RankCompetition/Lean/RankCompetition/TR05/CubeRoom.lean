module

public import RankCompetition.TR05.CubeDimension

/-!
Adjoining free simple columns modulo a fixed corner span.
An arbitrary finite indexing set can be used in a recursive split.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset StructureCompetition.RealProjection
open scoped Classical
namespace RankCompetition.TR05.Binary

open RankCompetition.TR05.Group RankCompetition.TR05.Group.Growth
variable {d k j : ℕ}

variable {I : Type} [Fintype I] {l : List ℕ}

def Fits (d : ℕ) (l : List ℕ) (k : ℕ) :=
  ∃ x : Fin k → Position d, ∀ w : Fin k → Coeff d,
    (∑ i, tang (cube d) (x i) (w i)) ∈ fixed d l → w = 0

theorem none (d : ℕ) (l : List ℕ) : Fits d l 0 :=
  ⟨0,fun _ _ => Subsingleton.elim _ _⟩

theorem number (e : I ≃ Fin k) {x : I → Position d}
    (h : ∀ w : I → Coeff d, (∑ i, tang (cube d) (x i) (w i)) ∈ fixed d l → w = 0) :
    Fits d l k := by
  refine ⟨x ∘ e.symm,?_⟩
  intro w hw
  rw [← e.sum_comp] at hw
  simp only [Function.comp_apply,Equiv.symm_apply_apply] at hw
  have hh := h (w ∘ e) hw
  ext i : 1
  simpa using congrFun hh (e.symm i)

omit [Fintype I] in
theorem joint {J : Finset I} (h : Fits d l J.card) :
    ∃ x : I → Position d,
      Function.Injective ((fixed d l).subtype.coprod (family (cube d) J x)) := by
  obtain ⟨y,hy⟩ := h
  let e : ↥J ≃ Fin J.card := Fintype.equivFinOfCardEq (Fintype.card_coe _)
  let x := fun i => if hi : i ∈ J then y (e ⟨i,hi⟩) else 0
  refine ⟨x,LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)⟩
  rintro ⟨u,z⟩ he
  change (u : Ambient d) + family (cube d) J x z = 0 at he
  have hh : family (cube d) J x z ∈ fixed d l := by
    rw [eq_neg_of_add_eq_zero_right he]
    exact Submodule.neg_mem _ u.property
  have hz : z ∘ e.symm = 0 := by
    apply hy
    rw [← e.sum_comp]
    change (∑ i : J, tang (cube d) (x i) (z i)) ∈ _ at hh
    simpa [x,Subtype.property] using hh
  have hz' : z = 0 := by
    funext i
    simpa using congrFun hz (e i)
  rw [hz',map_zero,add_zero] at he
  exact Prod.ext (Subtype.ext he) hz'

def Room (d : ℕ) (l : List ℕ) (J : Finset I) (x : I → Position d) : Prop :=
  ∀ (w : I → Coeff d) (a : I → ℝ),
    (∑ i ∈ J, tang (cube d) (x i) (w i)) + ∑ i ∈ Jᶜ, a i • (cube d).val (x i) ∈ fixed d l →
    (∀ i ∈ J, w i = 0) ∧ ∀ i ∈ Jᶜ, a i = 0

theorem general_room {J : Finset I} (h : Fits d l J.card)
    (hc : l.length + J.card*(d+1) + (Jᶜ).card ≤ 2^d) :
    General (Room d l J) := by
  have he := general_clear (cube d) (fixed d l).subtype disjoint_compl_right
    (joint (J:=J) h) (by
      simp only [Fintype.card_fin,Row,Fintype.card_finset]
      have := fixed_le d l
      omega)
  refine he.mono ?_
  intro x hx w a ha
  let t : fixed d l := ⟨_,ha⟩
  obtain ⟨h₁,h₂⟩ := apart_iff.mp hx (-t,fun i => w i) a (by
    change -(t : Ambient d) + family (cube d) J x (fun i => w i) +
      ∑ i ∈ Jᶜ, a i • (cube d).val (x i) = 0
    rw [family_apply,add_assoc]
    exact neg_add_cancel (t : Ambient d))
  exact ⟨fun i hi => congrFun (congrArg Prod.snd h₁) ⟨i,hi⟩,h₂⟩

end RankCompetition.TR05.Binary
