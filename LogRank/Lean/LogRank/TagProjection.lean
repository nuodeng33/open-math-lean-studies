module

public import LogRank.TagAgree

/-! An exact least-norm fit whose old part represents the original polynomial everywhere. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.NilTest

open Finset
open scoped Classical
variable {Z : Type} {d k s j : ℕ}

open Jet Matrix Square Compression Filter Topology
variable {X J : Type} {t θ L R ε C : ℝ}

variable [Fintype Z] [Fintype J]
variable {p : Key Z d → ℝ} (M : Marks J p k θ)
variable [DecidableEq J] {z : X → Z → ℝ} {x : X}

def Minimal (k : ℕ) (z : X → Z → ℝ) (L : ℝ) (p : Key Z d → ℝ) :=
  p ∈ Submodule.span ℝ (Set.range fun i => trimEval k (L⁻¹ • z i)) ∧
    ∀ q : Key Z d → ℝ, DegreeLE q k →
      (∀ i, Jet.eval (L⁻¹ • z i) ⬝ᵥ q = Jet.eval (L⁻¹ • z i) ⬝ᵥ p) →
      en p + en (p-q) = en q

omit [DecidableEq J] in
theorem candidate_deg (u : Key Z d → ℝ) (hu : DegreeLE u k)
    (t : ℝ) : DegreeLE (up J u + correction M t) k := by
  intro w hw
  rw [Pi.add_apply,up_degree J hu w hw,corr_degree M _ w hw,add_zero]

theorem marked_min (z : X → Z → ℝ) (hL : L ≠ 0) (ht : t ≠ 0) (hp : DegreeLE p k) :
    ∃ v : Key (Z ⊕ J) d → ℝ, DegreeLE v k ∧
      Minimal k (tagged M z L t) L v ∧ agrees M z L t v ∧
      (∀ u : Z → ℝ, Jet.eval u ⬝ᵥ down v = Jet.eval u ⬝ᵥ p) ∧
      en v ≤ en (up J p + correction M t) ∧ en (v - up J (down v)) ≤ en (correction M t) := by
  obtain ⟨v,hv,hs,hfit,hmin⟩ := minimize (candidate_deg M p hp t)
    (fun i => L⁻¹ • tagged M z L t i)
  have he := full_match M hL ht hp hv hfit
  refine ⟨v,hv,⟨hs,?_⟩,hfit,he,?_,?_⟩
  · intro q hq hh
    exact hmin q hq (fun i => (hh i).trans (hfit i))
  · exact (le_add_of_nonneg_right (en_nn _)).trans_eq
      (hmin _ (candidate_deg M p hp t) fun _ => rfl)
  refine up_residual_le ?_ (down_corr M t)
  refine (le_add_of_nonneg_right (en_nn _)).trans_eq
    (hmin _ (candidate_deg M (down v) (down_degree hv) t) ?_)
  intro i
  rw [dotProduct_add,dotProduct_add,up_eval,up_eval,he]

end LogRank.NilTest
