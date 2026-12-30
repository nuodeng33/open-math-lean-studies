import KSFullPairsSpecific

namespace KSFive
open KSLane KSPorts
open scoped Matrix Manifold ContDiff
noncomputable section

variable {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

abbrev Duo (A : Type) := Bool → A

def both (D : Bool → A →+ A) : Duo A →+ Duo A := product D

def pair (f g : A →+ B) : A →+ Duo B :=
  into (fun i : Bool => if i then g else f)

def line (f g : A →+ B) : Duo A →+ B where
  toFun x := f (x false) + g (x true)
  map_zero' := by simp
  map_add' x y := by simp only [Pi.add_apply,map_add]; abel

def table (f : Bool → Bool → A →+ B) : Duo A →+ Duo B :=
  into (fun i => line (f i false) (f i true))

def sign (b : Bool) : Duo A →+ Duo A where
  toFun x i := if b && i then -x i else x i
  map_zero' := by funext i; simp
  map_add' x y := by
    funext i
    simp only [Pi.add_apply]
    split
    · exact neg_add _ _
    rfl

theorem lineAt (f g : A →+ B) (x : Duo A) :
    line f g x = f (x false)+g (x true) := rfl

theorem tableAt (f : Bool → Bool → A →+ B) (x : Duo A) (i : Bool) :
    table f x i = f i false (x false)+f i true (x true) := rfl

theorem left (f g : A →+ B) (x : A) : pair f g x false=f x := rfl
theorem right (f g : A →+ B) (x : A) : pair f g x true=g x := rfl

theorem negate (x : Duo A) : sign true x true = -x true := rfl

theorem twice (b : Bool) (x : Duo A) : sign (!b) (sign b x) = sign true x := by
  funext i
  cases b <;> cases i <;> rfl

theorem signChain (b : Bool) (D : Bool → A →+ A) : chain (both D) (both D) (sign b) := by
  intro x
  funext i
  change D i (if b && i then -x i else x i) = if b && i then -(D i (x i)) else D i (x i)
  split
  · exact map_neg _ _
  rfl

end
end KSFive