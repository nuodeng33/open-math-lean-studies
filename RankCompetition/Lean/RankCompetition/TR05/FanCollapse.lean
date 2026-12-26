module

public import RankCompetition.TR05.FanSlices

/-!
Reinterpret the vanishing mixed differential as a solution of
the row equations. This also recovers all radial coefficients,
including the original distinguished scalar.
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

omit [Fintype I] in
theorem radial_free (E : Chart M R) (y v : X I M) (t : I → ℝ)
    (hu : change E H y v t = 0) (ht : t H.a = 0) : v = 0 ∧ t = 0 := by
  have hz (i j) : change E H y v t j i = 0 := congrFun (congrFun hu j) i
  have hb : v H.b = 0 := by
    funext m
    simpa [change,H.ne.symm,loc] using hz H.b (some m)
  have htb : t H.b = 0 := by
    simpa [change,loc,Chart.head] using hz H.a none
  have ha : v H.a = 0 := by
    funext m
    simpa [change,loc,Chart.head,htb,hb] using hz H.a (some m)
  have hr (i) : v i = 0 ∧ t i = 0 := by
    by_cases h₁ : i = H.a
    · subst i; exact ⟨ha,ht⟩
    by_cases h₂ : i = H.b
    · subst i; exact ⟨hb,htb⟩
    have hh : t i = 0 := by
      simpa [change,h₁,h₂,loc,Chart.coeff] using hz i none
    exact ⟨funext fun m => by
      simpa [change,h₁,h₂,loc,Chart.coeff,hh] using hz i (some m),hh⟩
  exact ⟨funext fun i => (hr i).1,funext fun i => (hr i).2⟩

variable {C H e}

def Detect (C : Chart K Q) (E : Chart M R) (H : Labels I) (x : X I K) (y : X I M) :=
  ∀ (v : X I M) (z : X I K) (t : I → ℝ), t H.a = (0 : ℝ) → E.Silent C H y v x z t → v = 0 ∧ z = 0 ∧ t = 0

theorem Test.detect {x : X I K} {g : Coeff (Option M) I} (E : Chart M R)
    (h : Test C H e univ x g) (hc : Complete H)
    (hx : x H.a e ≠ 0) (hg : ∀ i, g none i ≠ 0) : Detect C E H x (columns H g) := by
  intro v z t ht he
  obtain ⟨hz,hu⟩ := h.normal hx hg z _ (origin_change E H (columns H g) v t)
    (read hc g hg x z v t he)
  obtain ⟨hv,ht⟩ := radial_free H E _ _ _ hu ht
  exact ⟨hv,hz,ht⟩

end RankCompetition.TR05.Fan
