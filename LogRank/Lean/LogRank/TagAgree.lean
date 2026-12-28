module

public import LogRank.TagRows
public import LogRank.TagRead

/-! Interpolation at the marker values forces agreement on the entire original space. -/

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

def agrees (M : Marks J p k θ) (z : X → Z → ℝ) (L t : ℝ) (v : Key (Z ⊕ J) d → ℝ) :=
  ∀ i, Jet.eval (L⁻¹ • tagged M z L t i) ⬝ᵥ v =
    Jet.eval (L⁻¹ • tagged M z L t i) ⬝ᵥ (up J p + correction M t)

theorem allowed (hL : L ≠ 0) (ht : t ≠ 0) (hd : k ≤ d)
    (hn : ∀ i, Jet.eval (L⁻¹ • z i) ⬝ᵥ p ∈ ({0,θ} : Set ℝ))
    {v : Key (Z ⊕ J) d → ℝ} (hv : agrees M z L t v) (i : Extra X J k) :
    Jet.eval (L⁻¹ • tagged M z L t i) ⬝ᵥ v ∈ ({0,θ} : Set ℝ) := by
  rw [hv,dotProduct_add]
  rcases i with i|⟨j,i⟩
  · rw [old_scaled,up_eval,corr_old,add_zero]
    exact hn i
  rw [extra_scaled M z hL,up_eval,corr_tag M hd ht]
  exact M.hits j i

omit [DecidableEq J] [Fintype J] in
theorem extends_from_points (hp : DegreeLE p k) {u : Key Z d → ℝ}
    (hu : DegreeLE u k)
    (he : ∀ j, Jet.eval (M.a j) ⬝ᵥ u = Jet.eval (M.a j) ⬝ᵥ p) :
    ∀ y : Z → ℝ, Jet.eval y ⬝ᵥ u = Jet.eval y ⬝ᵥ p := by
  intro y
  rw [← trimEval_dot _ hu,← trimEval_dot _ hp]
  have hv := M.full y
  generalize trimEval (d := d) k y = w at hv ⊢
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨j,rfl⟩ := hv
    rw [trimEval_dot _ hu,trimEval_dot _ hp,he]
  | zero => simp
  | add u v _ _ h1 h2 => rw [add_dotProduct,add_dotProduct,h1,h2]
  | smul c u _ h => rw [smul_dotProduct,smul_dotProduct,h]

theorem full_match (hL : L ≠ 0) (ht : t ≠ 0) (hp : DegreeLE p k)
    {v : Key (Z ⊕ J) d → ℝ} (hv : DegreeLE v k) (hh : agrees M z L t v) :
    ∀ y : Z → ℝ, Jet.eval y ⬝ᵥ down v = Jet.eval y ⬝ᵥ p := by
  apply extends_from_points M hp (down_degree hv)
  intro j
  have hw : Function.Injective (fun i => M.w j i/t) :=
    fun _ _ he => M.inj j (div_left_inj₀ ht |>.mp he)
  have hdeg : DegreeLE (v - (up J p + correction M t)) k := by
    intro a ha
    rw [Pi.sub_apply,Pi.add_apply,hv a ha,up_degree J hp a ha,corr_degree M _ a ha,zero_add,
      sub_zero]
  have he := tag_interpolate hw (M.a j) j hdeg (fun i => by
    have hi := hh (.inr (j,i))
    rw [extra_scaled M z hL] at hi
    exact (dotProduct_sub _ _ _).trans (sub_eq_zero.mpr hi))
  rw [dotProduct_sub,dotProduct_add,up_eval,corr_old,add_zero,← eval_down] at he
  exact sub_eq_zero.mp he

end LogRank.NilTest
