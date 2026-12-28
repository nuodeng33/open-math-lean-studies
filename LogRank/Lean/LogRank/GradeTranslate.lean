module

public import LogRank.GradeProject
public import LogRank.JetReadError
public import LogRank.JetDampEval

/-! Moving an anchor or reducing a dilation preserves the prescribed moments. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Grade

open Finset Matrix Jet Moment
open scoped Classical
variable {X Y Z I L V : Type} {d k G B t b r n : ℕ}


variable (w : Z → ℕ)

theorem split_wt (l : List Z) (f : List Z → List Z → ℝ)
    (he : ∀ a b, (a.map w).sum + (b.map w).sum = (l.map w).sum → f a b = 0) :
    splitSum l f = 0 := by
  induction l generalizing f with
  | nil => exact he [] [] rfl
  | cons z l ih =>
    rw [splitSum]
    have h₁ (a b) (h : (a.map w).sum + (b.map w).sum = (l.map w).sum) :
        f (z::a) b = 0 := by
      apply he
      rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,add_assoc,h]
    have h₂ (a b) (h : (a.map w).sum + (b.map w).sum = (l.map w).sum) :
        f a (z::b) = 0 := by
      apply he
      rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,add_left_comm,h]
    rw [ih _ h₁,ih _ h₂,add_zero]

theorem cut_wt (a c u : Key Z d) (h : wt w a + wt w c ≠ wt w u) :
    cut Z d (a,c) u = 0 := by
  apply split_wt w
  intro p q hp
  unfold hits
  apply ite_eq_right
  rintro ⟨rfl,rfl⟩
  exact h hp

variable [Fintype Z] (G : ℕ) (z : X → Z → ℝ) (x : X)

theorem short_agree {v v' : Duo Z d → ℝ} {u : Key Z d} (hu : wt w u ≤ G)
    (h : ∀ a c : Key Z d, wt w a + wt w c ≤ G → a.val.length + c.val.length ≤ d →
       v (a,c) = v' (a,c)) :
    ((cut Z d)ᵀ *ᵥ v) u = ((cut Z d)ᵀ *ᵥ v') u := by
  apply sum_congr rfl
  rintro ⟨a,c⟩ _
  change cut Z d (a,c) u * v (a,c) = cut Z d (a,c) u * v' (a,c)
  by_cases he : wt w a + wt w c = wt w u
  · by_cases hl : a.val.length + c.val.length = u.val.length
    · rw [h a c (he.trans_le hu) (hl.trans_le u.property)]
    rw [cut_length _ _ _ hl,zero_mul,zero_mul]
  rw [cut_wt _ _ _ _ he,zero_mul,zero_mul]

theorem broad_translate (i : X) {v : Key Z d → ℝ} (hv : v ∈ broad w G z i) :
    mix v (Jet.eval (z i-z x)) ∈ broad w G z x := by
  obtain ⟨u,hu,h⟩ := hv
  refine ⟨_,translate_mem z x i hu,fun a ha => ?_⟩
  apply short_agree w G ha
  intro c e hce _
  exact congrArg (· * Jet.eval (z i-z x) e) (h c (by omega))

theorem damp_broad {c : ℝ} (hc : c ≠ 0) {v : Key Z d → ℝ}
    (hv : v ∈ broad w G (c • z) x) : damp Z d c *ᵥ v ∈ broad w G z x := by
  obtain ⟨u,hu,h⟩ := hv
  refine ⟨_,damp_space z x hc hu,fun a ha => ?_⟩
  rw [damp_apply,damp_apply,h a ha]

theorem damp_pos {c : ℝ} (hc : c ≠ 0) {v : Key Z d → ℝ}
    (hv : v ∈ pos w G (c • z) x) : damp Z d c *ᵥ v ∈ pos w G z x := by
  obtain ⟨h,h0⟩ := hv
  exact ⟨damp_broad w G z x hc h,by rw [damp_apply,h0,mul_zero]⟩

end LogRank.Grade
