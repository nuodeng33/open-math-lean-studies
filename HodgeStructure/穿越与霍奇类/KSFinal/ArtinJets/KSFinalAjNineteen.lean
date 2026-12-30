import KSFinalAjObserved

namespace KSFinal
noncomputable section
namespace ArtinJets
open Module Sections

open scoped Classical
variable {K V B : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup B] [Module K B]

def model (K : Type) [Field K] (r a : ℕ) :=
  measured K (Fin r→K) (Fin a→K)

theorem full (K : Type) [Field K] {r a : ℕ} (h : 2*tri r≤a) :
    Classified r (model K r a) := by
  have hh : 2*tri (finrank K (Fin r→K))≤finrank K (Fin a→K) := by simpa using h
  simpa only [model,finrank_fintype_fun_eq_card,Fintype.card_fin] using physical hh

def nineteen (K : Type) [Field K] := model K 19 380
def amount (i : ℕ) := 190+i+(20-i).choose 2

theorem numerical (i : ℕ) (hi : i≤19) : total 19 i=amount i := by
  unfold total bound tri amount
  rw [show (19:ℕ)+1=20 from rfl,show 19-i+1=20-i by omega,
    show (20:ℕ).choose 2=190 by decide,add_assoc]

theorem central (K : Type) [Field K] : Classified 19 (nineteen K) :=
  full K (by decide)

/-- The same coefficients and slots are used at orders one and two.
    Losses count maximal biorthogonal systems of liftable sections. -/
theorem nineteen_law (K : Type) [Field K] (x y : ℕ) :
    (Pareto (nineteen K) x y ↔ x≤19 ∧ x≠18 ∧ y=amount x) ∧
    (Pareto (nineteen K) x y ∧ invisible (nineteen K) x y ↔
        1≤x ∧ x≤17 ∧ y=amount x) := by
  rw [(central K).hidden,(central K).frontier]
  by_cases hx : x≤19
  · rw [numerical _ hx]
    omega
  omega

theorem nineteen_quota (K : Type) [Field K] (i : ℕ) (hi : i≤17) :
    IsGreatest {v | ∃ u,i≤u ∧ nineteen K u v} (amount i) ∧
    ∀ u,i≤u → nineteen K u (amount i) → u=i := by
  rw [← numerical _ (by omega)]
  refine ⟨(central K).quota (by omega),?_⟩
  exact fun _ hu h => (central K).forced (by omega) hu h

end ArtinJets
end
end KSFinal
