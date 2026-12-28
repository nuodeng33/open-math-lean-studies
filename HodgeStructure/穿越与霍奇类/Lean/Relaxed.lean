import Cubical
import ExactCube
set_option autoImplicit false
open scoped unitInterval
open Passage ExactCube
noncomputable section
namespace Relaxed

/-! Every list of d continuous policies is bad at a common parameter,
with a prescribed distinct failed coordinate for each policy. -/

def wish (y : ℝ) : ℝ := max (-1/9) (min (1/9) y)

theorem request (y : ℝ) : J (wish y) :=
  ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

theorem bad (y : ℝ) : 191/243 ≤ F (wish y) 0 y := by
  rw [← end_hi]
  by_cases hp : 1/9 ≤ y
  · rw [wish,min_eq_left hp,max_eq_right (by norm_num)]
    exact positive_axis (by constructor <;> norm_num) (by linarith)
  by_cases hn : y ≤ -1/9
  · rw [wish,max_eq_left ((min_le_right _ _).trans hn)]
    have h := positive_axis (e := 1/9) (by constructor <;> norm_num)
      (show 0 ≤ -y by linarith)
    rw [reflection,←neg_div] at h
    exact h
  rw [wish,min_eq_right (le_of_not_ge hp),max_eq_right (le_of_not_ge hn),end_hi]
  unfold F
  have h : y^2 ≤ 1/81 := by nlinarith
  linarith only [h,sq_nonneg (y^2)]

variable {d : ℕ}
abbrev PairBox (d : ℕ) := Fin d × Bool → I

def param (v : PairBox d) : Box d := fun i => v (i,true)
def entry (v : PairBox d) (i : Fin d) : I × Box d := (v (i,false),param v)

theorem continuous_entry (i : Fin d) : Continuous (fun v : PairBox d => entry v i) :=
  (continuous_apply (i,false)).prodMk (continuous_pi fun j => continuous_apply (j,true))

def field (M : Fin d → Policy d) (j : Fin d × Bool) (v : PairBox d) : ℝ :=
  if j.2 then tilt (v j) - wish ((M j.1).y j.1 (entry v j.1))
  else (M j.1).x j.1 (entry v j.1)

theorem simultaneous (M : Fin d → Policy d) :
    ∃ p : Box d, ∀ i, ∃ t, 191/243 ≤ val (M i) p i t := by
  have hc (j : Fin d × Bool) : Continuous (field M j) := by
    rcases j with ⟨i,b⟩
    cases b
    · exact ((M i).hx i).comp (continuous_entry i)
    · have ht : Continuous (fun v : PairBox d => tilt (v (i,true))) := by
        unfold tilt; fun_prop
      exact ht.sub (continuous_const.max
        (continuous_const.min (((M i).hy i).comp (continuous_entry i))))
  have hl (j : Fin d × Bool) (v : PairBox d) (hv : v j = 0) : field M j v ≤ 0 := by
    rcases j with ⟨i,b⟩
    cases b
    · simp [field,entry,hv,(M i).xl]
    · simp only [field,ite_true,hv,tilt_zero]
      exact sub_nonpos.mpr (request _).1
  have hr (j : Fin d × Bool) (v : PairBox d) (hv : v j = 1) : 0 ≤ field M j v := by
    rcases j with ⟨i,b⟩
    cases b
    · simp [field,entry,hv,(M i).xr]
    · simp only [field,ite_true,hv,tilt_one]
      exact sub_nonneg.mpr (request _).2
  obtain ⟨v,hv⟩ := Cubical.miranda _ hc hl hr
  refine ⟨param v, fun i => ⟨v (i,false), ?_⟩⟩
  have hx : (M i).x i (entry v i) = 0 := hv (i,false)
  have hy : tilt (param v i) = wish ((M i).y i (entry v i)) :=
    sub_eq_zero.mp (hv (i,true))
  change 191/243 ≤ F (tilt (param v i)) ((M i).x i (entry v i)) ((M i).y i (entry v i))
  rw [hx,hy]
  exact bad _

theorem need_more {B : ℝ} (hb : B < 191/243) (M : Fin d → Policy d) :
    ¬ Holds M B := by
  intro h
  obtain ⟨p,hp⟩ := simultaneous M
  obtain ⟨i,hi⟩ := h p
  obtain ⟨t,ht⟩ := hp i
  exact hb.not_ge (ht.trans (hi i t))

theorem too_few {n : ℕ} {B : ℝ} (hb : B < 191/243) (M : Fin n → Policy d)
    (h : Holds M B) : d+1 ≤ n := by
  have h₀ : Nonempty (Fin n) := ⟨(h (fun _ => 0)).choose⟩
  by_contra! h'
  let f := Fin.castLE (show n ≤ d by omega)
  let M' := M ∘ Function.invFun f
  apply need_more hb M'
  intro p
  obtain ⟨i,hi⟩ := h p
  have hinj : Function.Injective f := Fin.castLE_injective _
  exact ⟨f i,by simpa only [M',Function.comp_apply,Function.leftInverse_invFun hinj i] using hi⟩

/-- A common radial profile is enough for the relaxed budget. -/
def radius (t : I) : ℝ := Real.sqrt ((r 0)^2 - (center t)^2)

theorem core : (r 0)^2 = 1/2 := by linarith only [critical 0]

theorem rad_limits (t : I) : 0 ≤ radius t ∧ radius t ≤ 1 := by
  refine ⟨Real.sqrt_nonneg _, ?_⟩
  unfold radius
  rw [core]
  exact Real.sqrt_le_iff.mpr ⟨zero_le_one, by nlinarith [sq_nonneg (center t)]⟩

theorem common_price {e δ : ℝ} (hδ : 0 < δ) (hn : e ≤ δ) (t : I) :
    F e (center t) (radius t) ≤ 3/4 + δ := by
  have hb := semicircle_cost (e := 0) (x := center t) (a := r 0)
    (by constructor <;> norm_num)
    (by unfold center; constructor <;> linarith [t.property.1,t.property.2])
    (by linarith [(bounds (show J 0 by constructor <;> norm_num)).1])
    (by linarith [(bounds (show J 0 by constructor <;> norm_num)).2])
  change F 0 (center t) (radius t) ≤ H 0 at hb
  rw [middle] at hb
  have hl := pow_le_one₀ (rad_limits t).1 (rad_limits t).2 (n := 3)
  have hv := mul_le_mul_of_nonneg_right hn (pow_nonneg (rad_limits t).1 3)
  unfold F at *
  linarith only [hb, hv, mul_le_of_le_one_right hδ.le hl]

theorem interpolation {e z : ℝ} (he : J e) (h₀ : -1 ≤ z) (h₁ : z ≤ 1) (t : I) :
    F e (center t) (z * radius t) ≤ 1 := by
  let y := z * radius t
  let x := center t
  have hq : y^2 ≤ (radius t)^2 := by
    unfold y
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
  rcases le_total 0 ((r 0)^2-x^2) with h|h
  · have hs : x^2+y^2 ≤ 1/2 := by
      unfold radius at hq
      rw [show center t = x from rfl, Real.sq_sqrt h,core] at hq
      linarith
    have hye : e*y ≤ 1/2 := by
      have hev : e^2 ≤ 1/81 := by nlinarith [he.1,he.2]
      nlinarith [sq_nonneg (e-y),sq_nonneg x]
    change F e x y ≤ 1
    unfold F
    linarith only [sq_nonneg x,mul_le_mul_of_nonneg_right hye (sq_nonneg y),
      mul_le_mul_of_nonneg_right hs (show 0 ≤ x^2+y^2 by positivity)]
  · have hz : radius t = 0 := Real.sqrt_eq_zero_of_nonpos h
    rw [hz,mul_zero]
    have hx : (center t)^2 ≤ 1 := by unfold center; nlinarith [t.property.1,t.property.2]
    unfold F
    linarith only [sq_nonneg (center t),mul_le_mul_of_nonneg_right hx (sq_nonneg (center t))]

def width (d : ℕ) (δ : ℝ) := δ/((d:ℝ)+1)
def left (δ : ℝ) (i : Fin (d+1)) := (i.val:ℝ) * width d δ
def right (δ : ℝ) (i : Fin (d+1)) := ((i.val:ℝ)+1) * width d δ
def ramp (δ : ℝ) (i : Fin (d+1)) (s : I) :=
  max (-1:ℝ) (min 1 (1 - 2*(tilt s - left δ i) / width d δ))

theorem positive_width (d : ℕ) {δ : ℝ} (h : 0 < δ) : 0 < width d δ := by
  unfold width; positivity

theorem left_pos {δ : ℝ} (h : 0 < δ) (i : Fin (d+1)) : 0 ≤ left δ i :=
  mul_nonneg (Nat.cast_nonneg _) (positive_width d h).le

theorem right_bound {δ : ℝ} (h : 0 < δ) (i : Fin (d+1)) : right δ i ≤ δ := by
  have he : (i.val:ℝ)+1 ≤ (d:ℝ)+1 := by exact_mod_cast i.isLt
  unfold right
  apply (mul_le_mul_of_nonneg_right he (positive_width d h).le).trans
  unfold width
  rw [mul_div_cancel₀ _ (by positivity)]

theorem separate {δ : ℝ} (h : 0 < δ) (i j : Fin (d+1)) (hij : i < j) :
    right δ i ≤ left δ j :=
  mul_le_mul_of_nonneg_right (by exact_mod_cast (show i.val+1 ≤ j.val from hij))
    (positive_width d h).le

theorem clear {δ : ℝ} (h : 0 < δ) (p : Box d) :
    ∃ i : Fin (d+1), ∀ j, tilt (p j) ≤ left δ i ∨ right δ i ≤ tilt (p j) := by
  by_contra! hn
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice hn
  have ho (i j : Fin (d+1)) (hij : i < j) : f i ≠ f j := by
    intro he
    have h₁ := (hf i).2
    rw [he] at h₁
    exact (not_lt.mpr (separate h i j hij)) ((hf j).1.trans h₁)
  have hi : Function.Injective f := by
    intro i j he
    rcases lt_trichotomy i j with h|h|h
    · exact False.elim (ho i j h he)
    · exact h
    · exact False.elim (ho j i h he.symm)
  have hh := Fintype.card_le_of_injective f hi
  simp at hh

theorem off_window {δ : ℝ} (h : 0 < δ) (i : Fin (d+1)) (s : I)
    (hc : tilt s ≤ left δ i ∨ right δ i ≤ tilt s) (t : I) :
    F (tilt s) (center t) (ramp δ i s * radius t) ≤ 3/4 + δ := by
  have hw := positive_width d h
  have hh : right δ i = left δ i + width d δ := by unfold right left; ring
  rcases hc with hc|hc
  · have hq : 2*(tilt s - left δ i) / width d δ ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hw.le
    have hr : ramp δ i s = 1 := by
      rw [ramp,min_eq_left (by linarith),max_eq_right (by norm_num)]
    rw [hr,one_mul]
    exact common_price h (by linarith [right_bound h i]) t
  · have hq : 2 ≤ 2*(tilt s - left δ i) / width d δ :=
      (le_div_iff₀ hw).mpr (by linarith)
    have hr : ramp δ i s = -1 := by
      rw [ramp,max_eq_left ((min_le_right _ _).trans (by linarith))]
    rw [hr,neg_one_mul,reflection]
    exact common_price h (by linarith [left_pos h i]) t

def plans (δ : ℝ) (i : Fin (d+1)) : Policy d where
  x _ p := center p.1
  y j p := ramp δ i (p.2 j) * radius p.1
  hx _ := by unfold center; fun_prop
  hy _ := by unfold ramp tilt radius center; fun_prop
  xl := by intro j p; norm_num [center]
  xr := by intro j p; norm_num [center]
  yl := by
    intro j p
    rw [radius,endpoints (by constructor <;> norm_num) 0 (.inl rfl),mul_zero]
  yr := by
    intro j p
    rw [radius,endpoints (by constructor <;> norm_num) 1 (.inr rfl),mul_zero]

theorem safe (δ : ℝ) (i : Fin (d+1)) (p : Box d) : Good (plans δ i) p 1 := by
  intro j t
  exact interpolation (tilt_range (p j)) (le_max_left _ _)
    (max_le (by norm_num) (min_le_left _ _)) t

theorem works {B : ℝ} (h : 3/4 < B) : Holds (plans (d := d) (B-3/4)) B := by
  have hδ := sub_pos.mpr h
  intro p
  obtain ⟨i,hi⟩ := clear hδ p
  refine ⟨i,fun j t => ?_⟩
  exact (off_window hδ i (p j) (hi j) t).trans (by linarith)

/-- Sharp menu size with positive slack, including a bound on
the policies outside the inputs at which they are selected. -/
theorem exact_relaxed (d : ℕ) {B : ℝ} (ha : 3/4 < B) (hb : B < 191/243) :
    (∃ M : Fin (d+1) → Policy d, Holds M B ∧ ∀ i p, Good (M i) p 1) ∧
    (∀ n, ∀ M : Fin n → Policy d, Holds M B → d+1 ≤ n) :=
  ⟨⟨plans (B-3/4), works ha, safe _⟩, fun _ M => too_few hb M⟩

def high (d : ℕ) : Policy d := recipes (d := d) (fun _ => false)

theorem one_policy (d : ℕ) (hd : 0 < d) (B : ℝ) :
    (∃ P : Policy d, ∀ p, Good P p B) ↔ 191/243 ≤ B := by
  constructor
  · rintro ⟨P,hP⟩
    obtain ⟨p,hp⟩ := simultaneous (fun _ => P)
    obtain ⟨t,ht⟩ := hp ⟨0,hd⟩
    exact ht.trans (hP p _ t)
  · intro h
    exact ⟨high d, fun p j t => (high_arc (p j) t).trans
      ((extreme (tilt_range _)).2.trans h)⟩

theorem below {B : ℝ} (hd : 0 < d) (h : B < 3/4) (P : Policy d) :
    ¬ Good P (fun _ => base) B := by
  intro hp
  let j : Fin d := ⟨0,hd⟩
  let p : Box d := fun _ => base
  have hh := any_slice (tilt_range (p j)) (fun t => P.x j (t,p))
    (fun t => P.y j (t,p)) ((P.hx j).comp (continuous_id.prodMk continuous_const))
    (P.xl j p) (P.xr j p) (hp j)
  have ht : tilt (p j) = 0 := by unfold tilt; dsimp [p,base]; norm_num
  rw [ht,T,neg_zero,middle,min_self] at hh
  exact h.not_ge hh

end Relaxed
