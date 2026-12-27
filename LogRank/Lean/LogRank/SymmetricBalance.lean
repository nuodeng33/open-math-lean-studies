module

public import LogRank.RelativeBalance

/-! Two-sided relative balance on a single symmetric table. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Positive

open Finset
variable {I : Type} [Fintype I] {g : I → I → Bool} {w : I → I → ℝ}
    {H : ℕ} {C : ℝ}

omit [Fintype I] in
theorem box_swap (w : I → I → ℝ) (S T : Finset I) :
    box (Function.swap w) S T = box w T S := by
  unfold box
  rw [sum_comm]

theorem mass_both (w : I → I → ℝ) :
    mass (w + Function.swap w) = mass w + mass w := by
  rw [mass,box_add,box_swap w]
  rfl

theorem Quiet.symm (h : Quiet g H w) (hg : Function.swap g = g) :
    Quiet g H (w + Function.swap w) := by
  intro b S T
  have he : reward H g b (w + Function.swap w) =
      reward H g b w + Function.swap (reward H g b w) := by
    funext x y
    have hx : g y x = g x y := congrFun (congrFun hg x) y
    simp only [reward,Function.swap,Pi.add_apply,hx,add_mul]
  rw [mass_both,he,box_add,box_swap (reward H g b w),mul_add]
  exact add_lt_add (h b S T) (h b T S)

theorem symmetric_dual (hg : Function.swap g = g) :
    ¬ Edge g H H C ↔
      ∃ p : I → I → ℝ, (∀ x y, 0 ≤ p x y) ∧ Function.swap p = p ∧
        mass p = 1 ∧ Smooth p C ∧ Balanced g H p := by
  rw [missing_edge]
  constructor
  · rintro ⟨w,hp,hs,hq⟩
    let v := w + Function.swap w
    have hn (x y) : 0 ≤ v x y := add_nonneg (hp x y) (hp y x)
    have hv : Smooth v C := by
      intro x y
      unfold v
      rw [mass_both,Pi.add_apply,Pi.add_apply,mul_add,mul_add]
      exact add_le_add (hs x y) (hs y x)
    obtain ⟨ha,hb,hc,hd⟩ := (hq.symm hg).normalize hv hn
    refine ⟨_,ha,?_,hb,hc,(quiet_iff_balanced hb).mp hd⟩
    funext x y
    change (mass v)⁻¹ * (w y x+w x y) = (mass v)⁻¹ * (w x y+w y x)
    rw [add_comm]
  rintro ⟨p,hp,_,hm,hs,hb⟩
  exact ⟨p,hp,hs,(quiet_iff_balanced hm).mpr hb⟩

/-- Every exponent is fixed before the table, with the original
ordinary rank and no promise on undefined entries. -/
def Obstructions (t : ℕ) : Prop :=
  ∀ A p : ℕ, ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I)
    (g : I → I → Bool) (w : I → I → ℝ),
      let s := (bitMatrix g).rank
      let H := quota A p s
      Special g t ∧ (∀ x y, 0 ≤ w x y) ∧ Function.swap w = w ∧ mass w = 1 ∧
        Smooth w (cap H H (max 4 s)) ∧ Balanced g H w

theorem failure_iff_balance (t : ℕ) : ¬ Claim ↔ Obstructions t := by
  rw [claim_iff_edge t]
  constructor
  · intro hn A p
    by_contra he
    apply hn
    refine ⟨A,p,fun I _ _ g hs => ?_⟩
    by_contra hc
    obtain ⟨w,h⟩ := (symmetric_dual hs.2.1).mp hc
    exact he ⟨I,inferInstance,inferInstance,g,w,hs,h⟩
  rintro h ⟨A,p,ht⟩
  obtain ⟨I,_,_,g,w,hs,hw⟩ := h A p
  exact (symmetric_dual hs.2.1).mpr ⟨w,hw⟩ (ht I g hs)

end LogRank.Positive
