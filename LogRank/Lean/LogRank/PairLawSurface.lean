module

public import LogRank.PairLawMarginal

/-! Regular vertices of the selected color and their neighborhoods. The floor is relative to the true density. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.PairLaw

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real Moment JointPick
variable {a b c p δ ε t : ℝ}

variable [Fintype X] [Fintype Y] {f : X → Y → Bool} {w : Bool}
variable {S : Finset X} {T : Finset Y}

structure Surface (f : X → Y → Bool) (w : Bool) (p δ : ℝ) (n : ℕ) : Prop where
  pos : 0 < p
  half : p ≤ 1/2
  tol : 0 < δ
  small : δ ≤ 1/4
  thin : tiny n ≤ δ^2
  enough : tiny n ≤ p/2
  eq : rate f w univ univ = p
  floor : Floor f w univ univ n (δ^2)

def good (f : X → Y → Bool) (w : Bool) (p δ : ℝ) :=
  regular (deg f w univ) p δ

def near (f : X → Y → Bool) (w : Bool) (x : X) :=
  univ.filter fun y => f x y ≠ w

theorem Surface.swap (u : Surface f w p δ n) : Surface (Function.swap f) w p δ n :=
  ⟨u.pos,u.half,u.tol,u.small,u.thin,u.enough,(reverse f w _ _).trans u.eq,u.floor.swap⟩

omit [Fintype X] in
theorem hit_eq (f : X → Y → Bool) (w : Bool) (x : X) : hit f w x = ind (near f w x) := by
  funext y
  by_cases h : f x y = w <;> simp [hit,near,ind,h]

omit [Fintype X] in
theorem near_mass (f : X → Y → Bool) (w : Bool) (x : X) :
    prob (near f w x) = deg f w univ x := by rw [← chance,← hit_eq]; rfl

theorem bounds {x : X} (hx : x ∈ good f w p δ) :
    (1-δ)*p ≤ deg f w univ x ∧ deg f w univ x ≤ (1+δ)*p := by
  have hh : |deg f w univ x-p| ≤ δ*p := (mem_filter.mp hx).2
  constructor <;> linarith only [(abs_le.mp hh).1,(abs_le.mp hh).2]

theorem Surface.large [Nonempty Y] (u : Surface f w p δ n) {x : X} (hx : x ∈ good f w p δ) :
    tiny n ≤ prob (near f w x) ∧ tiny n ≤ prob (near f w x)ᶜ := by
  rw [compl,near_mass]
  have hh := mul_le_mul_of_nonneg_right u.small u.pos.le
  obtain ⟨hl,hr⟩ := bounds hx
  constructor <;> linarith only [u.half,u.enough,hh,hl,hr,u.pos]

variable [Nonempty X] [Nonempty Y]

theorem Surface.lower (u : Surface f w p δ n)
    (hs : tiny n ≤ prob S) (ht : tiny n ≤ prob T) :
    (1-δ^2)*p ≤ rate f w S T := by
  rw [← u.eq]
  exact u.floor _ (subset_univ _) _ (subset_univ _)
    (by rw [card_univ];exact big_iff.mp hs) (by rw [card_univ];exact big_iff.mp ht)

theorem Surface.dev (u : Surface f w p δ n) :
    mean (fun i => |deg f w univ i-p|) ≤ 4*δ^2*p :=
  deviation (deg_nn _ _ _) u.eq u.pos.le u.thin fun S hs =>
    u.lower hs (big_iff.mpr (by rw [card_univ];exact Nat.le_mul_of_pos_left _ (by positivity)))

theorem Surface.few (u : Surface f w p δ n) : prob (good f w p δ)ᶜ ≤ 4*δ :=
  few_bad u.dev u.pos u.tol

theorem Surface.edges (u : Surface f w p δ n) :
    mean (fun i => ind (good f w p δ)ᶜ i * deg f w univ i) ≤ 8*δ*p :=
  edge_loss u.dev u.pos u.tol (u.small.trans (by norm_num))

end LogRank.PairLaw
