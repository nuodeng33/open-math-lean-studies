module

public import TensorFrontiers.TR19.Borsuk.Labels
public import TensorFrontiers.TR19.Borsuk.Subdivision

/-! Nested hemispheres of the signed coordinate simplex. The boundary of each hemisphere consists of the previous one and its antipode. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TensorFrontiers.TR19.Borsuk

variable {X : Type} [InvolutiveNeg X] (x y z w : X)

def H₁ (g : Cochain X) : Bit := g [y,x] + g [y,-x]

def H₂ (g : Cochain X) : Bit := H₁ x y (push z g) + H₁ x (-y) (push z g)

def H₃ (g : Cochain X) : Bit := H₂ x y z (push w g) + H₂ x y (-z) (push w g)

theorem H₁_add (g h : Cochain X) :
    H₁ x y (g+h) = H₁ x y g + H₁ x y h := by
  simp only [H₁,Pi.add_apply]
  ac_rfl

theorem H₂_add (g h : Cochain X) :
    H₂ x y z (g+h) = H₂ x y z g + H₂ x y z h := by
  simp only [H₂,push_add,H₁_add]
  ac_rfl

theorem H₁_cob (g : Cochain X) : H₁ x y (cob g) = g [x] + g [-x] := by
  simp only [H₁,cob_cons,cob_nil,add_zero,push]
  grind

theorem H₂_cob (g : Cochain X) :
    H₂ x y z (cob g) = H₁ x y (g + antipode g) := by
  simp only [H₂,push_cob,H₁_add,H₁_cob]
  rw [show H₁ x y (antipode g) = H₁ x (-y) g by
    simp only [H₁,antipode,List.map_cons,List.map_nil,neg_neg]
    ac_rfl]
  grind

theorem H₃_cob (g : Cochain X) :
    H₃ x y z w (cob g) = H₂ x y z (g + antipode g) := by
  simp only [H₃,push_cob,H₂_add,H₂_cob]
  rw [show H₂ x y z (antipode g) = H₂ x y (-z) g by
    simp only [H₂,H₁,push,antipode,List.map_cons,List.map_nil,neg_neg]
    ac_rfl]
  grind

theorem obstruction (L : X → Label) (c : List X → X) (r : ℕ)
    (hc : ∀ x, c [x] = x) (ha : ∀ l, c (l.map Neg.neg) = -c l)
    (hx : L (-x) = flip (L x))
    (h₁ : H₁ x y (refineN c 2 r (cob (g₀ L) + (g₁ L + antipode (g₁ L)))) = 0)
    (h₂ : H₂ x y z (refineN c 3 r (cob (g₁ L) + (g₂ L + antipode (g₂ L)))) = 0)
    (h₃ : H₃ x y z w (refineN c 4 r (cob (g₂ L))) = 0) : False := by
  rw [refineN_add,refineN_cob,H₁_add,H₁_cob,refineN_single c hc,
    refineN_single c hc,show g₀ L [x] + g₀ L [-x] = 1 by
      simp only [g₀,hx,flip]; grind] at h₁
  rw [refineN_add,refineN_cob,H₂_add,H₂_cob,← refineN_antipode c ha,
    ← refineN_add] at h₂
  rw [refineN_cob,H₃_cob,← refineN_antipode c ha,← refineN_add] at h₃
  rw [h₃,add_zero] at h₂
  rw [h₂,add_zero] at h₁
  exact one_ne_zero h₁

end TensorFrontiers.TR19.Borsuk
