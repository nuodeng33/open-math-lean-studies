import PFMask

namespace PFBridge.Ext

theorem square_zero (m : Bool) : bits (H m ⬝ H m) = 0 := by
  cases m with
  | false => exact h_square
  | true => rw [cup_left_congr _ shear_h, cup_right_congr _ shear_h, h_square]

theorem cup_kill (m : Bool) (p : Form) : bits (H m ⬝ (H m ⬝ p)) = 0 := by
  rw [cup_assoc, cup_left_congr p (show bits (H m ⬝ H m) = bits [] from square_zero m)]
  rfl

theorem pass_to_boundary (m : Bool) (p q : Form) (h : bits (F m) = bits (p ++ H m ⬝ q)) :
    bits (H m ⬝ F m) = bits (H m ⬝ p) := by
  rw [cup_right_congr (H m) h, cup_append, cup_kill,Nat.xor_zero]

theorem shear_witness : bits (H false ⬝ F false) ≠ bits (H true ⬝ F true) := by
  intro e
  apply defect_nonzero
  rw [← shear_defect,bits_append,e,Nat.xor_self]

/-- There is no invariant pair of candidate cycles even when the
two boundary adjustments may be chosen independently. -/
theorem no_invariant_lift (p q : Bool → Form)
    (inv : bits (p false) = bits (p true))
    (fit : ∀ m, bits (F m) = bits (p m ++ H m ⬝ q m)) : False := by
  apply shear_witness
  rw [pass_to_boundary false _ _ (fit false),pass_to_boundary true _ _ (fit true)]
  rw [cup_right_congr _ inv, cup_left_congr _ shear_h]

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

theorem triangle_both (m : Bool) : bits (F m) =
    bits (Z m ++ (H m ⬝ C m) ++ (T m ⬝ sumV m)) := by
  cases m with
  | false => exact triangle
  | true => decide +kernel

theorem quadratic_term_necessary (w : Bool → Form)
    (fit : ∀ m, bits (T m ⬝ sumV m) = bits (H m ⬝ w m)) : False := by
  apply no_invariant_lift Z (fun m => C m ++ w m) shear_z.symm
  intro m
  rw [triangle_both m,bits_append,bits_append,fit m,bits_append,cup_append,Nat.xor_assoc]

end PFBridge.Ext
