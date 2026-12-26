module

public import TensorFrontiers.TR19.Borsuk.Patches
public import TensorFrontiers.TR19.Borsuk.Hemispheres

/-! The signed-label obstruction on arbitrarily small simplices in the annulus. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TensorFrontiers.TR19.Borsuk

private theorem sum_zero {x y : Bit} (hx : x = 0) (hy : y = 0) : x+y=0 := by
  rw [hx,hy,add_zero]

theorem H₁_zero {g : Cochain Space}
    (h : ∀ s, g [point s 1,point s 0] = 0) : H₁ (axis 0) (axis 1) g = 0 :=
  sum_zero (h ![true,true,true,true]) (h ![false,true,true,true])

theorem H₂_zero {g : Cochain Space}
    (h : ∀ s, g [point s 2,point s 1,point s 0] = 0) :
    H₂ (axis 0) (axis 1) (axis 2) g = 0 :=
  sum_zero
    (sum_zero (h ![true,true,true,true]) (h ![false,true,true,true]))
    (sum_zero (h ![true,false,true,true]) (h ![false,false,true,true]))

theorem H₃_zero {g : Cochain Space}
    (h : ∀ s, g [point s 3,point s 2,point s 1,point s 0] = 0) :
    H₃ (axis 0) (axis 1) (axis 2) (axis 3) g = 0 :=
  sum_zero
    (sum_zero
      (sum_zero (h ![true,true,true,true]) (h ![false,true,true,true]))
      (sum_zero (h ![true,false,true,true]) (h ![false,false,true,true])))
    (sum_zero
      (sum_zero (h ![true,true,false,true]) (h ![false,true,false,true]))
      (sum_zero (h ![true,false,false,true]) (h ![false,false,false,true])))

variable {L : Space → Label} {r : ℕ}

theorem piece_zero {k : ℕ} {g : Cochain Space} (hk : k ≤ 4) (s : Signs)
    {l : List Space} (hl : l.length = k) (hs : ∀ x ∈ l, x ∈ patch s)
    (hf : ∀ z, Mesh shell ((15/16 : ℝ)^r*2) z → Valid L z)
    (hg : ∀ z : List Space, Valid L z → z.length = k → g z = 0) :
    refineN centre k r g l = 0 := by
  apply refineN_zero hk (patch_mid s) (by norm_num) hl (patch_mesh hs)
  intro z hz hm
  exact hg z (hf z ⟨fun x hx => patch_shell s (hm.inside x hx),hm.diam⟩) hz

theorem fan (hf : ∀ z, Mesh shell ((15/16 : ℝ)^r*2) z → Valid L z) : False := by
  have hx : L (-axis 0) = flip (L (axis 0)) := by
    have h : axis 0 ∈ shell := patch_shell _ (point_mem ![true,true,true,true] 0)
    apply (hf [axis 0] _).odd _ (by simp)
    exact ⟨by simpa using h,by simp; positivity⟩
  apply obstruction (axis 0) (axis 1) (axis 2) (axis 3) L centre r
    centre_single centre_neg hx
  · apply H₁_zero
    intro s
    exact piece_zero (by decide) s rfl (by simp [point_mem]) hf (fun _ => edge_eq)
  · apply H₂_zero
    intro s
    exact piece_zero (by decide) s rfl (by simp [point_mem]) hf (fun _ => tri_eq)
  apply H₃_zero
  intro s
  exact piece_zero (by decide) s rfl (by simp [point_mem]) hf (fun _ => tetra_eq)

end TensorFrontiers.TR19.Borsuk
