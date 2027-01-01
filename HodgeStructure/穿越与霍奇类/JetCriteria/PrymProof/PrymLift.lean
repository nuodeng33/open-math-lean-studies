namespace PrymLift

theorem twoSides (u v : Nat) (left : u = 0 ∨ u = 4)
    (right : v = 0 ∨ v = 4) (opposite : u = 0 ↔ v ≠ 0) :
    u+v = 4 := by omega

theorem branch (base high a b : Nat)
    (first : (2*base:Int)-2 = 2*(2*(a:Int)-2)+4)
    (second : (2*high:Int)-2 = 2*(2*(b:Int)-2)+4)
    (degree : (2*high:Int)-2 = 2*(2*(base:Int)-2))
    (genus : base=3) :
    high = 5 ∧ a=1 ∧ b=2 := by omega

theorem connected (u v z g : Nat) (left : u = 0 ∨ u = 4)
    (right : v = 0 ∨ v = 4) (opposite : u = 0 ↔ v ≠ 0)
    (rh : (8:Int) = 2*(2*(z:Int)-2)+u+v)
    (parts : z = 1+g) : u+v ≠ 0 ∧ u+v ≠ 8 ∧ z = 2 ∧ g = 1 := by
  have h := twoSides u v left right opposite
  have b := branch 3 5 1 z (by decide) (by omega) (by decide) rfl
  omega

end PrymLift