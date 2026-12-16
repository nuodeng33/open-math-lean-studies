import MAISO4Fans3
import MAISO4Universal
/-! # Complete chamber coverage, including all ties -/
open scoped BigOperators Classical
namespace MAIS.O4.Dense
noncomputable section
variable {a b c t x y r p w z D : ℝ}

namespace Pack

def Triple (x y z t : ℝ) := 0 ≤ F x y z t ∧ 0 ≤ F y x z t ∧ 0 ≤ F z x y t

theorem chart {A B C D : V} (h : Cone.Positive ⟨A,B,C,D⟩)
    (h' : Cone.Positive ⟨B,A,C,D⟩) (h'' : Cone.Positive ⟨C,A,B,D⟩)
    {x y z t : ℝ} (p q r w : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hw : 0 ≤ w)
    (ha : A.eval p q r w = x) (hb : B.eval p q r w = y)
    (hc : C.eval p q r w = z) (hd : D.eval p q r w = t) : Triple x y z t := by
  rw [←ha,←hb,←hc,←hd]
  exact ⟨h p q r w hp hq hr hw,h' p q r w hp hq hr hw,h'' p q r w hp hq hr hw⟩

theorem chamber0 {x y z t : ℝ} (_h : 0 ≤ z) (hy : z ≤ y) (_hx : y ≤ x)
    (hu : y+z ≤ x) (ht : 0 ≤ t) (hw : t ≤ z) : Triple x y z t := by
  apply chart branch198 leaf200 leaf201 (z-t) (y-z) (x-y-z) (t)
  all_goals norm_num [V.eval] <;> linarith

theorem chamber1 {x y z t : ℝ} (h : 0 ≤ z) (_hy : z ≤ y) (_hx : y ≤ x)
    (hu : y+z ≤ x) (ht : z ≤ t) (hw : t ≤ y) : Triple x y z t := by
  apply chart branch407 leaf412 leaf413 (z) (y-t) (x-y-z) (-z+t)
  all_goals norm_num [V.eval] <;> linarith

theorem chamber2 {x y z t : ℝ} (_h : 0 ≤ z) (hy : z ≤ y) (_hx : y ≤ x)
    (hu : y+z ≤ x) (ht : y ≤ t) (hw : t ≤ y+z) : Triple x y z t := by
  apply chart leaf414 leaf415 leaf416 (y+z-t) (y-z) (x-y-z) (-y+t)
  all_goals norm_num [V.eval] <;> linarith

theorem chamber3 {x y z t : ℝ} (h : 0 ≤ z) (hy : z ≤ y) (_hx : y ≤ x)
    (_hu : y+z ≤ x) (ht : y+z ≤ t) (hw : t ≤ x) : Triple x y z t := by
  apply chart leaf417 leaf418 leaf419 (z) (y-z) (x-t) (-y-z+t)
  all_goals norm_num [V.eval] <;> linarith

theorem chamber4 {x y z t : ℝ} (_h : 0 ≤ z) (hy : z ≤ y) (_hx : y ≤ x)
    (hu : y+z ≤ x) (ht : x ≤ t) (hw : t ≤ x+z) : Triple x y z t := by
  apply chart leaf420 leaf421 leaf422 (x+z-t) (y-z) (x-y-z) (-x+t)
  all_goals norm_num [V.eval] <;> linarith

theorem chamber5 {x y z t : ℝ} (h : 0 ≤ z) (_hy : z ≤ y) (_hx : y ≤ x)
    (hu : y+z ≤ x) (ht : x+z ≤ t) (hw : t ≤ x+y) : Triple x y z t := by
  apply chart leaf423 leaf424 leaf425 (z) (x+y-t) (x-y-z) (-x-z+t)
  all_goals norm_num [V.eval] <;> linarith

theorem chamber6 {x y z t : ℝ} (_h : 0 ≤ z) (hy : z ≤ y) (_hx : y ≤ x)
    (hu : y+z ≤ x) (ht : x+y ≤ t) (hw : t ≤ x+y+z) : Triple x y z t := by
  apply chart leaf426 leaf427 leaf428 (x+y+z-t) (y-z) (x-y-z) (-x-y+t)
  all_goals norm_num [V.eval]; linarith

theorem chamber7 {x y z t : ℝ} (_h : 0 ≤ z) (hy : z ≤ y) (hx : y ≤ x)
    (_hu : x ≤ y+z) (ht : 0 ≤ t) (hw : t ≤ y+z-x) : Triple x y z t := by
  apply chart branch490 branch517 leaf541 (-x+y+z-t) (y-z) (x-y) (t)
  all_goals norm_num [V.eval] <;> linarith

theorem chamber8 {x y z t : ℝ} (_h : 0 ≤ z) (hy : z ≤ y) (_hx : y ≤ x)
    (hu : x ≤ y+z) (ht : y+z-x ≤ t) (hw : t ≤ z) : Triple x y z t := by
  apply chart branch566 leaf592 leaf593 (-x+y+z) (y-z) (z-t) (x-y-z+t)
  all_goals norm_num [V.eval]; linarith

theorem chamber9 {x y z t : ℝ} (_h : 0 ≤ z) (_hy : z ≤ y) (hx : y ≤ x)
    (hu : x ≤ y+z) (ht : z ≤ t) (hw : t ≤ y) : Triple x y z t := by
  apply chart leaf594 leaf595 leaf596 (-x+y+z) (y-t) (x-y) (-z+t)
  all_goals norm_num [V.eval]; linarith

theorem chamber10 {x y z t : ℝ} (_h : 0 ≤ z) (hy : z ≤ y) (_hx : y ≤ x)
    (hu : x ≤ y+z) (ht : y ≤ t) (hw : t ≤ x) : Triple x y z t := by
  apply chart leaf597 leaf598 leaf599 (-x+y+z) (y-z) (x-t) (-y+t)
  all_goals norm_num [V.eval]; linarith

theorem chamber11 {x y z t : ℝ} (_h : 0 ≤ z) (hy : z ≤ y) (hx : y ≤ x)
    (_hu : x ≤ y+z) (ht : x ≤ t) (hw : t ≤ y+z) : Triple x y z t := by
  apply chart leaf600 leaf601 leaf602 (y+z-t) (y-z) (x-y) (-x+t)
  all_goals norm_num [V.eval]; linarith

theorem chamber12 {x y z t : ℝ} (_h : 0 ≤ z) (hy : z ≤ y) (_hx : y ≤ x)
    (hu : x ≤ y+z) (ht : y+z ≤ t) (hw : t ≤ x+z) : Triple x y z t := by
  apply chart leaf603 leaf604 leaf605 (-x+y+z) (y-z) (x+z-t) (-y-z+t)
  all_goals norm_num [V.eval]; linarith

theorem chamber13 {x y z t : ℝ} (_h : 0 ≤ z) (_hy : z ≤ y) (hx : y ≤ x)
    (hu : x ≤ y+z) (ht : x+z ≤ t) (hw : t ≤ x+y) : Triple x y z t := by
  apply chart leaf606 leaf607 leaf608 (-x+y+z) (x+y-t) (x-y) (-x-z+t)
  all_goals norm_num [V.eval]; linarith

theorem chamber14 {x y z t : ℝ} (_h : 0 ≤ z) (hy : z ≤ y) (hx : y ≤ x)
    (_hu : x ≤ y+z) (ht : x+y ≤ t) (hw : t ≤ 2*y+z) : Triple x y z t := by
  apply chart leaf609 leaf610 leaf611 (2*y+z-t) (y-z) (x-y) (-x-y+t)
  all_goals norm_num [V.eval]; linarith

theorem chamber15 {x y z t : ℝ} (_h : 0 ≤ z) (hy : z ≤ y) (_hx : y ≤ x)
    (hu : x ≤ y+z) (ht : 2*y+z ≤ t) (hw : t ≤ x+y+z) : Triple x y z t := by
  apply chart leaf612 leaf613 leaf614 (-x+y+z) (y-z) (x+y+z-t) (-2*y-z+t)
  all_goals norm_num [V.eval]; linarith

theorem ordered {x y z t : ℝ} (h : 0 ≤ z) (hy : z ≤ y) (hx : y ≤ x)
    (ht : 0 ≤ t) (hu : t ≤ x+y+z) : Triple x y z t := by
  rcases le_total (y+z) x with hr|hr
  · rcases le_total t (z) with hp|hn1
    · exact chamber0 h hy hx hr ht hp
    rcases le_total t (y) with hp|hn2
    · exact chamber1 h hy hx hr hn1 hp
    rcases le_total t (y+z) with hp|hn3
    · exact chamber2 h hy hx hr hn2 hp
    rcases le_total t (x) with hp|hn4
    · exact chamber3 h hy hx hr hn3 hp
    rcases le_total t (x+z) with hp|hn5
    · exact chamber4 h hy hx hr hn4 hp
    rcases le_total t (x+y) with hp|hn6
    · exact chamber5 h hy hx hr hn5 hp
    exact chamber6 h hy hx hr hn6 hu
  · rcases le_total t (y+z-x) with hp|hn1
    · exact chamber7 h hy hx hr ht hp
    rcases le_total t (z) with hp|hn2
    · exact chamber8 h hy hx hr hn1 hp
    rcases le_total t (y) with hp|hn3
    · exact chamber9 h hy hx hr hn2 hp
    rcases le_total t (x) with hp|hn4
    · exact chamber10 h hy hx hr hn3 hp
    rcases le_total t (y+z) with hp|hn5
    · exact chamber11 h hy hx hr hn4 hp
    rcases le_total t (x+z) with hp|hn6
    · exact chamber12 h hy hx hr hn5 hp
    rcases le_total t (x+y) with hp|hn7
    · exact chamber13 h hy hx hr hn6 hp
    rcases le_total t (2*y+z) with hp|hn8
    · exact chamber14 h hy hx hr hn7 hp
    exact chamber15 h hy hx hr hn8 hu

theorem F_switch (a b c t : ℝ) : F a b c t = F a c b t := by
  have he (n : ℕ) (v : ℝ) : delta n b c v = delta n c b v := by
    unfold delta
    rw [add_left_comm b c]
    ring
  have h₁ : H a b c (-t) = H a c b (-t) := by unfold H;rw [he,he]
  have h₂ : M a b c (-t) = M a c b (-t) := by unfold M;rw [he,h₁]
  have h₃ : G a b c = G a c b := by unfold G;dsimp only;rw [add_comm (c^2)];ring
  unfold F;dsimp only
  rw [add_comm (c^2),h₁,h₂,h₃]
  ring

theorem central : Central := by
  intro a b c ha hb hc t ht hu
  rcases le_total b a with h₁|h₁
  · rcases le_total c b with h₂|h₂
    · exact (ordered hc.le h₂ h₁ ht hu).1
    rcases le_total c a with h₃|h₃
    · rw [F_switch]
      exact (ordered hb.le h₂ h₃ ht (by linarith)).1
    rw [F_switch]
    exact (ordered hb.le h₁ h₃ ht (by linarith)).2.1
  · rcases le_total c a with h₂|h₂
    · exact (ordered hc.le h₂ h₁ ht (by linarith)).2.1
    rcases le_total c b with h₃|h₃
    · exact (ordered ha.le h₂ h₃ ht (by linarith)).2.2
    rw [F_switch]
    exact (ordered ha.le h₁ h₃ ht (by linarith)).2.2

theorem dense_bound : Rank.DenseThree := dense_of_central central

#print axioms central
#print axioms dense_bound

end Pack

end
end MAIS.O4.Dense
