module

public import RankCompetition.TR05.FanSystem

/-!
Recover angular coefficients first and the changes in the coefficient
matrix second. A mask selects the active columns. The two labels
of a collision always occur on the same side of the mask.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Fan

open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
open RankCompetition.TR05.Confluence
variable {I J K Q L R M A B : Type}

variable [Fintype I] (C : Chart K Q) (H : Labels I) (e : K)

def Balanced (T : Finset I) : Prop := H.a ∈ T ↔ H.b ∈ T

def clip (T : Finset I) (z : X I K) : X I K :=
  fun i => if i ∈ T then z i else 0

def Localized (T : Finset I) (g : Coeff L I) : Prop :=
  ∀ j i, i ∉ T → g j i = 0

variable {C H e} {T : Finset I} {x : X I K} {g : Coeff L I}

omit [Fintype I] in
theorem Balanced.read (h : Balanced H T) (C : Chart K Q) (x z : X I K)
    (i : I) (hi : i ∈ T) : move C H x i (clip T z) = move C H x i z := by
  by_cases h₁ : i = H.a
  · subst i
    simp [move_apply,clip,h.mp hi]
  by_cases h₂ : i = H.b
  · subst i
    simp [move_apply,clip,H.ne.symm,hi,h.mpr hi]
  simp [move_apply,clip,h₁,h₂,hi]

theorem clip_row (h : Balanced H T) (hg : Localized T g) (C : Chart K Q)
    (x z : X I K) (j : L) (u : I → ℝ) :
    row C H x (clip T z) (g j) u = row C H x z (g j) u := by
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ T
  · rw [h.read C x z i hi]
  rw [hg j i hi,zero_smul,zero_smul]

theorem test_iff : Test C H e T x g ↔
    ∀ (z : X I K) (u : Coeff L I), z H.a e = 0 → (∀ i, i ∉ T → z i = 0) →
      (∀ j, row C H x z (g j) (u j) = 0) → z = 0 ∧ u = 0 := by
  rw [Test,← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  constructor
  · intro h z u he hz hr
    have hm : (z,u) = (0 : Data L I K) := h (z,u) (by
      refine Prod.ext (funext hr) (Prod.ext he ?_)
      funext i
      by_cases hi : i ∈ T
      · simp [system,hi]
      simp [system,hi,hz _ hi])
    exact ⟨congrArg Prod.fst hm,congrArg Prod.snd hm⟩
  rintro h ⟨z,u⟩ ht
  obtain ⟨hz,hu⟩ := h z u (congrArg (fun v => v.2.1) ht) (by
    intro i hi
    simpa [system,hi] using congrFun (congrArg (fun v => v.2.2) ht) i)
    (fun j => congrFun (congrArg Prod.fst ht) j)
  exact Prod.ext hz hu

theorem Test.restrict (h : Test C H e T x g) (hb : Balanced H T) (hg : Localized T g)
    (z : X I K) (u : Coeff L I) (he : z H.a e = 0)
    (hr : ∀ j, row C H x z (g j) (u j) = 0) :
    (∀ i ∈ T, z i = 0) ∧ u = 0 := by
  have ha : clip T z H.a e = 0 := by by_cases ht : H.a ∈ T <;> simp [clip,ht,he]
  obtain ⟨hz,hu⟩ := test_iff.mp h (clip T z) u ha
    (fun i hi => by simp [clip,hi]) (fun j => (clip_row hb hg C x z _ _).trans (hr j))
  exact ⟨fun i hi => by simpa [clip,hi] using congrFun hz i,hu⟩

end RankCompetition.TR05.Fan
