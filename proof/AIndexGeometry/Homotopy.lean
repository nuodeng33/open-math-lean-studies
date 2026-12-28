module

public import AIndexGeometry.Rectangle
public import ARealIndexLocal.FreeWinding

@[expose] public section
namespace MultiplicationBudget.AIndexGeometry
open unitInterval Set
open MultiplicationBudget.AIndexGrid MultiplicationBudget.AEndWinding MultiplicationBudget.ARealIndexLocal
noncomputable section
local instance : Fact (0 < (2*Real.pi : ℝ)) := ⟨by positivity⟩

def box (l r b t : ℝ) : Set (ℝ × ℝ) := {q | l ≤ q.1 ∧ q.1 ≤ r ∧ b ≤ q.2 ∧ q.2 ≤ t}

theorem linear_bounds {lo hi x y : ℝ} (hx : lo≤x ∧ x≤hi) (hy : lo≤y ∧ y≤hi) (s : I) :
    lo ≤ linear x y s ∧ linear x y s ≤ hi := by
  unfold linear
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr s.property.2),mul_nonneg (sub_nonneg.mpr hy.1) s.property.1]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr s.property.2),mul_nonneg (sub_nonneg.mpr hy.2) s.property.1]

theorem line_box {l r b t : ℝ} {x y : ℝ × ℝ} (hx : x ∈ box l r b t) (hy : y ∈ box l r b t) :
    range (line x y) ⊆ box l r b t := by
  rintro _ ⟨s,rfl⟩
  exact ⟨(linear_bounds ⟨hx.1,hx.2.1⟩ ⟨hy.1,hy.2.1⟩ s).1,
    (linear_bounds ⟨hx.1,hx.2.1⟩ ⟨hy.1,hy.2.1⟩ s).2,
    (linear_bounds ⟨hx.2.2.1,hx.2.2.2⟩ ⟨hy.2.2.1,hy.2.2.2⟩ s).1,
    (linear_bounds ⟨hx.2.2.1,hx.2.2.2⟩ ⟨hy.2.2.1,hy.2.2.2⟩ s).2⟩

theorem rect_box {l r b t : ℝ} (hlr : l≤r) (hbt : b≤t) (s : I) : rect l r b t s ∈ box l r b t := by
  have h : range (rect l r b t) ⊆ box l r b t := by
    unfold rect
    simp only [Path.trans_range,union_subset_iff]
    have a : (l,b) ∈ box l r b t := ⟨le_rfl,hlr,le_rfl,hbt⟩
    have c : (r,b) ∈ box l r b t := ⟨hlr,le_rfl,le_rfl,hbt⟩
    have d : (r,t) ∈ box l r b t := ⟨hlr,le_rfl,hbt,le_rfl⟩
    have e : (l,t) ∈ box l r b t := ⟨le_rfl,hlr,hbt,le_rfl⟩
    exact ⟨⟨⟨line_box a c,line_box c d⟩,line_box d e⟩,line_box e a⟩
  exact h ⟨s,rfl⟩

theorem circle_box {l r b t R : ℝ} (hR : 0<R) (hL : l≤-R) (hRr : R≤r) (hB : b≤-R) (hT : R≤t) (a : ℝ) :
    circlePoint R a ∈ box l r b t := by
  change l≤R*Real.cos a ∧ R*Real.cos a≤r ∧ b≤R*Real.sin a ∧ R*Real.sin a≤t
  exact ⟨by nlinarith [mul_nonneg hR.le (show 0≤Real.cos a+1 by linarith [Real.neg_one_le_cos a])],
    by nlinarith [mul_nonneg hR.le (show 0≤1-Real.cos a by linarith [Real.cos_le_one a])],
    by nlinarith [mul_nonneg hR.le (show 0≤Real.sin a+1 by linarith [Real.neg_one_le_sin a])],
    by nlinarith [mul_nonneg hR.le (show 0≤1-Real.sin a by linarith [Real.sin_le_one a])]⟩

theorem blend_box {l r b t : ℝ} {x y : ℝ × ℝ} (hx : x ∈ box l r b t) (hy : y ∈ box l r b t) (s : I) :
    blend s x y ∈ box l r b t := by
  have e : blend s x y = (linear x.1 y.1 s,linear x.2 y.2 s) := by
    apply Prod.ext <;> unfold blend linear <;> dsimp <;> ring
  rw [e]
  exact ⟨(linear_bounds ⟨hx.1,hx.2.1⟩ ⟨hy.1,hy.2.1⟩ s).1,
    (linear_bounds ⟨hx.1,hx.2.1⟩ ⟨hy.1,hy.2.1⟩ s).2,
    (linear_bounds ⟨hx.2.2.1,hx.2.2.2⟩ ⟨hy.2.2.1,hy.2.2.2⟩ s).1,
    (linear_bounds ⟨hx.2.2.1,hx.2.2.2⟩ ⟨hy.2.2.1,hy.2.2.2⟩ s).2⟩

lemma circle_ne (R : ℝ) (hR : 0<R) (a : ℝ) : circlePoint R a ≠ (0,0) := by
  intro he
  have h1 := congrArg Prod.fst he
  have h2 := congrArg Prod.snd he
  change R*Real.cos a=0 at h1
  change R*Real.sin a=0 at h2
  rw [mul_eq_zero,or_iff_right hR.ne'] at h1 h2
  nlinarith [Real.sin_sq_add_cos_sq a]

lemma circle_period (R a : ℝ) : circlePoint R (a+2*Real.pi) = circlePoint R a := by
  simp [circlePoint,Real.sin_add_two_pi,Real.cos_add_two_pi]

def punctured (l r b t : ℝ) : Set (ℝ × ℝ) := box l r b t \ {(0,0)}

theorem rect_circle_winding (F : ℝ × ℝ → AddCircle (2*Real.pi)) (l r b t R : ℝ)
    (hR : 0<R) (hL : l≤-R) (hRr : R≤r) (hB : b≤-R) (hT : R≤t)
    (hF : ContinuousOn F (punctured l r b t)) :
    ∃ (γ : Path (F (l,b)) (F (l,b)))
      (δ : Path (F (circlePoint R a0)) (F (circlePoint R a0))),
      (∀ u, γ u=F (rect l r b t u)) ∧
      (∀ u, δ u=F (circlePoint R (a0+2*Real.pi*(u:ℝ)))) ∧
      loopWinding γ = loopWinding δ := by
  have hl : l<0 := by linarith
  have hr : 0<r := by linarith
  have hb : b<0 := by linarith
  have ht : 0<t := by linarith
  let H : I × I → ℝ × ℝ := fun su => blend su.1 (rect l r b t su.2) (circlePoint R (anglePath su.2))
  have Hc : Continuous H := by unfold H blend circlePoint; fun_prop
  have Hd (su : I × I) : H su ∈ punctured l r b t :=
    ⟨blend_box (rect_box (by linarith) (by linarith) _) (circle_box hR hL hRr hB hT _) _,
      rect_blend_nonzero l r b t R hl hr hb ht hR su.1 su.2⟩
  let H' : C(I × I,AddCircle (2*Real.pi)) := ⟨F ∘ H,hF.comp_continuous Hc Hd⟩
  have hH' (s : I) : H' (s,1)=H' (s,0) := by
    change F (blend s (rect l r b t 1) (circlePoint R (anglePath 1))) =
      F (blend s (rect l r b t 0) (circlePoint R (anglePath 0)))
    rw [Path.target,Path.source,Path.target,Path.source,angle_gap,circle_period]
  let G : I × I → ℝ × ℝ := fun su => circlePoint R
    (linear (anglePath su.2) (a0+2*Real.pi*(su.2:ℝ)) su.1)
  have Gc : Continuous G := by unfold G circlePoint linear; fun_prop
  have Gd (su : I × I) : G su ∈ punctured l r b t := ⟨circle_box hR hL hRr hB hT _,circle_ne R hR _⟩
  let G' : C(I × I,AddCircle (2*Real.pi)) := ⟨F ∘ G,hF.comp_continuous Gc Gd⟩
  have hG' (s : I) : G' (s,1)=G' (s,0) := by
    change F (circlePoint R (linear (anglePath 1) (a0+2*Real.pi*(1:I):ℝ) s)) =
      F (circlePoint R (linear (anglePath 0) (a0+2*Real.pi*(0:I):ℝ) s))
    rw [Path.target,Path.source,angle_gap]
    simp [linear,circle_period]
  have eH := free_loop_winding H' hH' 0 1
  have eG := free_loop_winding G' hG' 0 1
  have hmid : increment (loopSlice H' hH' 1) = increment (loopSlice G' hG' 0) := by
    apply increment_congr
    intro u
    change F (blend 1 (rect l r b t u) (circlePoint R (anglePath u))) =
      F (circlePoint R (linear (anglePath u) (a0+2*Real.pi*(u:ℝ)) 0))
    simp [blend]
  rw [loop_increment,loop_increment] at hmid
  have hm : loopWinding (loopSlice H' hH' 1) = loopWinding (loopSlice G' hG' 0) := by exact_mod_cast hmid
  let γ : Path (F (l,b)) (F (l,b)) := {
    toFun u := F (rect l r b t u)
    continuous_toFun := by
      have he : (fun u : I => F (rect l r b t u)) = loopSlice H' hH' 0 := by
        funext u
        change F (rect l r b t u) = F (blend 0 (rect l r b t u) (circlePoint R (anglePath u)))
        simp [blend]
      rw [he]; exact (loopSlice H' hH' 0).continuous
    source' := by rw [Path.source]
    target' := by rw [Path.target] }
  let δ : Path (F (circlePoint R a0)) (F (circlePoint R a0)) := {
    toFun u := F (circlePoint R (a0+2*Real.pi*(u:ℝ)))
    continuous_toFun := by
      have he : (fun u : I => F (circlePoint R (a0+2*Real.pi*(u:ℝ)))) = loopSlice G' hG' 1 := by
        funext u
        change F (circlePoint R (a0+2*Real.pi*(u:ℝ))) = F (circlePoint R (linear (anglePath u) (a0+2*Real.pi*(u:ℝ)) 1))
        simp
      rw [he]; exact (loopSlice G' hG' 1).continuous
    source' := by simp
    target' := by simp [circle_period] }
  refine ⟨γ,δ,fun _ => rfl,fun _ => rfl,?_⟩
  have e1 : increment γ = increment (loopSlice H' hH' 0) := by
    apply increment_congr; intro u
    change F (rect l r b t u) = F (blend 0 (rect l r b t u) (circlePoint R (anglePath u)))
    simp [blend]
  have e2 : increment δ = increment (loopSlice G' hG' 1) := by
    apply increment_congr; intro u
    change F (circlePoint R (a0+2*Real.pi*(u:ℝ))) = F (circlePoint R (linear (anglePath u) (a0+2*Real.pi*(u:ℝ)) 1))
    simp
  rw [loop_increment,loop_increment] at e1 e2
  have ef : (loopWinding γ : ℝ) = (loopWinding δ : ℝ) := by rw [e1,eH,hm,eG,← e2]
  exact_mod_cast ef
end
end MultiplicationBudget.AIndexGeometry
