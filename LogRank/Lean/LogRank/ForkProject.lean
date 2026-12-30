module

public import LogRank.ForkQuotient

/-! Project only the first input when bounding its conditional entropy. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Fork

open scoped Classical
open LogRank.Spread

variable {G : Type} [Fintype G] [AddCommGroup G] [Module (ZMod 2) G]

private theorem project_noise (proj : G →ₗ[ZMod 2] G)
    (hi : ∀ x, proj (proj x) = proj x) (p q : Law G) :
    Fork.loss (law p proj) q ≤ Fork.loss (law p proj) (law q proj) := by
  let m := pair p q
  let A := fun z : G × G => proj z.1
  let X := fun z : G × G => proj z.1 + z.2
  let Y := fun z : G × G => proj z.1 + proj z.2
  have h := condition_more m (F := Y) (J := X) A (by
    intro x y he
    simpa only [X,Y,map_add,hi] using congrArg proj he)
  have hj (f : G → G) :
      joint m (fun z => proj z.1 + f z.2) A = H (law p proj) + info q f := by
    apply Eq.trans _ (info_pair p q proj f)
    apply info_same
    intro z w
    simp only [A,Prod.mk.injEq]
    constructor
    · rintro ⟨he,ha⟩
      rw [ha] at he
      exact ⟨ha,add_left_cancel he⟩
    exact fun h => ⟨congrArg₂ (· + ·) h.1 h.2,h.1⟩
  have hx : info m X = H (plus (law p proj) q) := by
    rw [info,show law m X = _ from plus_laws p q proj (fun x => x),law_id]
  have hy : info m Y = H (plus (law p proj) (law q proj)) :=
    congrArg H (plus_laws p q proj proj)
  have hx' : joint m X A = H (law p proj) + H q := by
    simpa only [info_id] using hj (fun x => x)
  have hy' : joint m Y A = H (law p proj) + H (law q proj) := hj proj
  rw [given,given,hx',hy',hx,hy] at h
  exact h

omit [Module (ZMod 2) G] in
private theorem flat_double (v p q : Law G) (hv : R v v = 0) :
    H (plus (plus p v) (plus q v)) ≤ H (plus (plus p q) v) := by
  have h := sum_drop (plus p q) v v
  rw [plus_assoc p v,← plus_assoc v q,plus_comm v q,plus_assoc p q]
  unfold R at hv
  simp only [plus_assoc] at h ⊢
  linarith only [h,hv]

/-- The second law is arbitrary and need not be supported on the image. -/
theorem projected (ht : Binary G) (v : Law G) (hv : R v v = 0) :
    ∃ proj : G →ₗ[ZMod 2] G, (∀ x, proj (proj x) = proj x) ∧
      Real.log (Fintype.card (LinearMap.ker proj) : ℝ) = H v ∧
      ∀ p q : Law G, Fork.loss (law p proj) q ≤
        Fork.loss (plus p v) (plus q v) - H v := by
  obtain ⟨proj,hi,hc,he⟩ := project ht v hv
  refine ⟨proj,hi,hc,?_⟩
  intro p q
  apply (project_noise proj hi p q).trans
  have ha : plus (law p proj) (law q proj) = law (plus p q) proj := by
    rw [← plus_laws,plus,law_comp]
    simp only [map_add]
  rw [Fork.loss,Fork.loss,ha,he,he,he]
  linarith only [flat_double v p q hv]

end LogRank.Fork
