module

public import RankCompetition.TR05.MultiKernel
public import RankCompetition.TR05.MultiReady

/-!
Recover all coefficients after clearing the ordinary motions. The same
parameter realizes every row test, including both distinguished rows.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset StructureCompetition.RealProjection
open scoped Classical
namespace RankCompetition.TR05.Group


namespace Growth

open Block
variable {d : ℕ} {n : Fin d → ℕ} {S : Finset (Fin d)}
    {I K Q : Type} {D : Type} [AddCommGroup D] [Module ℝ D]


variable {C : Chart K Q} {H : Labels I} {x : I → K → ℝ}

theorem scalar_apart {B : D →ₗ[ℝ] (Q → ℝ)} {J : Finset I}
    (hj : J ⊆ H.s) (h : Clear C B J (H.s \ J) x) :
    Apart B H.s (C.val ∘ x) := by
  apply apart_iff.mpr
  intro u f he
  have hJ : B u + (∑ i ∈ J, tang C (x i) (f i,0)) +
      ∑ i ∈ H.s \ J, f i • C.val (x i) = 0 := by
    rw [← sum_sdiff hj (f:=fun i => f i • (C.val ∘ x) i),add_comm (∑ i ∈ H.s \ J,
      f i • (C.val ∘ x) i)] at he
    simpa only [Function.comp_apply,tang,LinearMap.coe_mk,AddHom.coe_mk,map_zero,
      add_zero,add_assoc] using he
  rw [← family_apply C J x (fun i => (f i,0))] at hJ
  obtain ⟨hz,hg⟩ := apart_iff.mp h (u,fun i => (f i,(0:K → ℝ))) f hJ
  refine ⟨congrArg Prod.fst hz,?_⟩
  intro i hi
  by_cases h' : i ∈ J
  · exact congrArg Prod.fst (congrFun (congrArg Prod.snd hz) ⟨i,h'⟩)
  exact hg i (mem_sdiff.mpr ⟨hi,h'⟩)

variable {J M R : Type} [DecidableEq J] {E : Chart M R} {P : Plan I J}
    {y v : I → M → ℝ} {z : I → K → ℝ} {t : I → ℝ}

theorem motions (h : E.Silent C H y v x z t) (hy : Select E H P y)
    (hx : ∀ j, RowTest C H P j x) (h₀ : x H.b = 0) (h₁ : x H.a = 1) :
    z H.a = 0 ∧ z H.b = 0 ∧ ∀ i ∈ H.s, z i = 0 := by
  have project' := Chart.apply_rows (C:=C) (H:=H) (x:=x) (z:=z)
    (A:=E.der (y H.b) (y H.a)) (B:=E.val (y H.b)) (G:=E.val ∘ y)
    (a:=E.head H y v t) (b:=E.der (y H.b) (v H.b)) (f:=E.coeff y v t) h
  obtain ⟨l,ha,hb,hs⟩ := hy P.a P.ne
  have hh := project' l
  rw [ha,ite_eq_left rfl,hb] at hh
  have hmain (j : J) (hj : j = P.a ∨ j = P.b) :
      Clear C (C.main (x H.b) (x H.a)) (P.row H j) (H.s \ P.row H j) x := by
    rw [h₀,h₁]
    simpa only [RowTest,ite_eq_left hj] using hx j
  obtain ⟨hw,hv⟩ := vanish_velocity (P.subset H _) hh hs (hmain P.a (Or.inl rfl))
  have he (i : I) (hi : i ∈ H.s) (he : i ∉ P.row H P.b) : z i = 0 := by
    by_cases hi' : P.place i = P.a
    · exact hv i ((P.mem H i hi P.a).mpr hi')
    have notb : P.place i ≠ P.b := fun e => he ((P.mem H i hi _).mpr e)
    obtain ⟨l',hl,hl',hg⟩ := hy _ notb
    have hh' := project' l'
    rw [hl,ite_eq_right hi',hl'] at hh'
    apply vanish_others (P.subset H _) hh' hg _ i ((P.mem H i hi _).mpr rfl)
    rw [h₀,h₁]
    simpa [RowTest,hi',notb] using hx (P.place i)
  have hp := h E.pivot
  simp only [Chart.der_pivot,Chart.val_pivot] at hp
  have hm (i : I) (hi : i ∈ H.s) :
      (1:ℝ) • C.der (x i) (z i) = if i ∈ P.row H P.b then C.der (x i) (z i) else 0 := by
    by_cases e : i ∈ P.row H P.b
    · simp [e]
    simp [e,he _ hi e]
  obtain ⟨h₁',h₂',h₃'⟩ := vanish_pivot (P.subset H P.b) hp hm
    (hmain P.b (Or.inr rfl)) hw
  exact ⟨h₁',h₂',fun i hi => by
    by_cases h' : i ∈ P.row H P.b
    · exact h₃' i h'
    exact he _ hi h'⟩

end Growth
end RankCompetition.TR05.Group
