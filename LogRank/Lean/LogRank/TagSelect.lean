module

public import LogRank.TagProjection

/-! Degree k+1 suffices to remove every auxiliary group from a positive moment. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.NilTest

open Finset
open scoped Classical
variable {Z : Type} {d k s j : ℕ}

open Jet Matrix Square Compression Filter Topology
variable {X J : Type} {t θ L R ε C : ℝ}

variable [Fintype Z]
variable {p : Key Z d → ℝ} (M : Marks J p k θ)

def picked (M : Marks J p k θ) (L t : ℝ) (j : J) : Key (Z ⊕ J) d → ℝ :=
  mark d (Sum.inr j) (M.sep j) (t/L)

theorem pick_cont (L : ℝ) (j : J) : Continuous (fun t => picked M L t j) :=
  (mark_cont _ _ _).comp (continuous_id.div_const L)

@[simp] theorem pick_zero (L : ℝ) (j : J) : picked M L 0 j = 0 := by
  rw [picked,zero_div,mark_zero (M.off j)]

variable [Fintype J] [DecidableEq J] {z : X → Z → ℝ} {x : X}

theorem read_pick (hd : k+1 ≤ d) (hL : L ≠ 0) (ht : t ≠ 0) (hx : z x = 0)
    (j : J) (i : Extra X J k) :
    Jet.erase (Jet.eval (tagged M z L t i - tagged M z L t (.inl x))) ⬝ᵥ picked M L t j =
      Sum.elim (fun _ => (0 : ℝ)) (fun a => if j = a.1 then 1 else 0) i := by
  rw [anchor M hx,sub_zero,erase_eval,sub_dotProduct,← eval_zero,
    picked,mark_eval ((M.cap j).trans hd),mark_eval ((M.cap j).trans hd)]
  simp only [Pi.zero_apply,mul_zero,M.off,sub_zero]
  rcases i with i|⟨l,i⟩
  · simp [tagged,M.off]
  by_cases he : j = l
  · subst l
    simp only [tagged,Pi.smul_apply,smul_eq_mul,Sum.elim_inr,Pi.single_eq_same,ite_true]
    rw [show t/L * (L * (M.w j i / t)) = M.w j i by field_simp,M.on]
  simp [tagged,M.off,he]

def cleanMoment (M : Marks J p k θ) (L t : ℝ) (v : Key (Z ⊕ J) d → ℝ) :=
  down v - ∑ j : J, (v ⬝ᵥ picked M L t j) • Jet.erase (Jet.eval (d := d) (L • M.a j))

omit [DecidableEq J] in
@[simp] theorem clean_zero (L : ℝ) (v : Key (Z ⊕ J) d → ℝ) :
    cleanMoment M L 0 v = down v := by
  simp [cleanMoment]

omit [Fintype Z] [Fintype J] [DecidableEq J] in
theorem down_erase (u : Z ⊕ J → ℝ) :
    down (Jet.erase (Jet.eval (d := d) u)) = Jet.erase (Jet.eval (fun i => u (.inl i))) := by
  rw [erase_eval,erase_eval,← eval_zero,← eval_zero]
  exact (downL.map_sub _ _).trans
    (congrArg₂ (· - ·) (down_eval _) (down_eval _))

end LogRank.NilTest
