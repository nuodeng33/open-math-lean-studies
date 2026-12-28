module
public import RollingFourier.HistoryRetainedLaw
public import RollingFourier.OneStep
public import RollingFourier.ProductCosts

@[expose] public section
namespace MultiplicationBudget.RollingFourier
open Finset MeasureTheory WeightedSinc OriginalOuter
noncomputable section

structure RetainedLevel (M : Law) where
  T : ℕ
  S : Finset (Fin T)
  pos : 0<S.card
  rejected : ℕ
  length_eq : T=S.card+rejected
  sample : Fin T→ℤ
  bad : Set ℝ
  δ : ℝ
  s : ℝ
  η : ℝ
  measurable : MeasurableSet bad
  exceptional : (volume.restrict (Set.Icc (0:ℝ) 1)).real bad≤η
  δpos : 0≤δ
  spos : 0<s
  approx : ∀ t∈Set.Icc (0:ℝ) 1, t∉bad →
    ‖WeightedSinc.fourier (prefixWeight : Fin T→ℝ) sample t-M.phi t‖≤δ

def RetainedLevel.out {M : Law} (r : RetainedLevel M) : Law := retainedLaw r.S r.pos r.sample

def RetainedLevel.eps {M : Law} (r : RetainedLevel M) : ℝ := (r.rejected:ℝ)/r.S.card

def RetainedLevel.price {M : Law} (r : RetainedLevel M) (h : ℕ) : ℝ :=
  (1+r.eps)^(2*h)*(1+r.δ/r.s)^(2*h)

def RetainedLevel.error {M : Law} (r : RetainedLevel M) (h : ℕ) : ℝ := (r.s+r.δ)^(2*h)+r.η

lemma RetainedLevel.one_le_price {M : Law} (r : RetainedLevel M) (h : ℕ) : 1≤r.price h := by
  have he : 0≤r.eps := by unfold RetainedLevel.eps; positivity
  have hd : 0≤r.δ/r.s := div_nonneg r.δpos r.spos.le
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (one_le_pow₀ (by linarith))

lemma RetainedLevel.error_nonneg {M : Law} (r : RetainedLevel M) (h : ℕ) : 0≤r.error h := by
  have hη : 0≤r.η := measureReal_nonneg.trans r.exceptional
  unfold RetainedLevel.error
  positivity [r.spos,r.δpos]

def jointIntegral (p v : Law) : ℝ :=
  ∫ t in Set.Icc (0:ℝ) 1, ‖p.phi t‖^2*‖v.phi t‖^2

lemma joint_repeat (p v : Law) (h : ℕ) :
    jointIntegral (p.repeat h) v = ∫ t in Set.Icc (0:ℝ) 1, ‖p.phi t‖^(2*h)*‖v.phi t‖^2 := by
  simp [jointIntegral,Law.phi_repeat,norm_pow,← pow_mul,Nat.mul_comm]

lemma joint_combine (p q v : Law) : jointIntegral (p.combine q) v = jointIntegral p (q.combine v) := by
  unfold jointIntegral
  simp only [Law.phi_combine,norm_mul,mul_pow]
  congr 1
  funext t
  ring

lemma joint_comm (p v : Law) : jointIntegral p v=jointIntegral v p := by
  unfold jointIntegral
  simp [mul_comm]

lemma joint_context_swap (p q v : Law) : jointIntegral p (q.combine v)=jointIntegral q (p.combine v) := by
  unfold jointIntegral
  simp only [Law.phi_combine,norm_mul,mul_pow]
  congr 1
  funext t
  ring

lemma joint_repeat_pair (p q v : Law) (h : ℕ) :
    jointIntegral ((p.combine q).repeat h) v=jointIntegral (p.repeat h) ((q.repeat h).combine v) := by
  rw [joint_repeat]
  unfold jointIntegral
  simp only [Law.phi_combine,Law.phi_repeat,norm_mul,norm_pow,← pow_mul,mul_pow]
  congr 1
  funext t
  rw [Nat.mul_comm h 2]
  ring

lemma joint_repeat_sum (p v : Law) (h : ℕ) :
    jointIntegral ((p.combine p).repeat h) v=jointIntegral (p.repeat (2*h)) v := by
  rw [joint_repeat,joint_repeat]
  simp only [Law.phi_combine,norm_mul,pow_two]
  congr 1
  funext t
  congr 1
  ring

lemma RetainedLevel.transfer {M : Law} (r : RetainedLevel M) (h : ℕ) (v : Law) :
    jointIntegral (r.out.repeat h) v≤r.price h*(jointIntegral (M.repeat h) v+r.error h) := by
  have H := rolling_one_step r.S r.pos r.rejected (by simpa using r.length_eq) r.sample h M
    (fun _ => v) (fun _ => 1) 1 r.bad r.δ r.s r.η r.measurable r.exceptional r.δpos r.spos r.approx
  rw [joint_repeat,joint_repeat]
  simp only [RetainedLevel.out,retainedLaw_phi]
  have H' : (∫ t in Set.Icc (0:ℝ) 1, ‖WeightedSinc.fourier (retainedWeight r.S) r.sample t‖^(2*h)*‖v.phi t‖^2) ≤
      (1+r.eps)^(2*h)*((1+r.δ/r.s)^(2*h)*(∫ t in Set.Icc (0:ℝ) 1, ‖M.phi t‖^(2*h)*‖v.phi t‖^2)+r.error h) := by
    simpa [RetainedLevel.eps,RetainedLevel.error,add_assoc] using H
  refine H'.trans ?_
  unfold RetainedLevel.price
  have hp : 1≤(1+r.δ/r.s)^(2*h) := one_le_pow₀ (by have := div_nonneg r.δpos r.spos.le; linarith)
  have he := r.error_nonneg h
  have he' := mul_le_mul_of_nonneg_right hp he
  have Hnon : 0≤(1+r.eps)^(2*h) := by unfold RetainedLevel.eps; positivity
  calc
    _ ≤ (1+r.eps)^(2*h)*((1+r.δ/r.s)^(2*h)*(∫ t in Set.Icc (0:ℝ) 1, ‖M.phi t‖^(2*h)*‖v.phi t‖^2)+(1+r.δ/r.s)^(2*h)*r.error h) :=
      mul_le_mul_of_nonneg_left (add_le_add_right (by simpa using he') _) Hnon
    _ = _ := by ring

inductive RollingTree : Law → Type 1
  | leaf (p : Law) : RollingTree p
  | sum {p : Law} (prev : RollingTree p) (next : RetainedLevel (p.combine p)) : RollingTree next.out
  | merge {p q : Law} (left : RollingTree p) (right : RollingTree q) (next : RetainedLevel (p.combine q)) : RollingTree next.out

def RollingTree.folded : {p : Law} → RollingTree p → ℕ → Law
  | _,.leaf p,h => p.repeat h
  | _,.sum prev _,h => prev.folded (2*h)
  | _,.merge left right _,h => (left.folded h).combine (right.folded h)

def RollingTree.price : {p : Law} → RollingTree p → ℕ → ℝ
  | _,.leaf _,_ => 1
  | _,.sum prev next,h => next.price h*prev.price (2*h)
  | _,.merge left right next,h => next.price h*(left.price h*right.price h)

def RollingTree.error : {p : Law} → RollingTree p → ℕ → ℝ
  | _,.leaf _,_ => 0
  | _,.sum prev next,h => next.error h+prev.error (2*h)
  | _,.merge left right next,h => next.error h+(left.error h+right.error h)

lemma RollingTree.one_le_price {p : Law} (tree : RollingTree p) (h : ℕ) : 1≤tree.price h := by
  induction tree generalizing h with
  | leaf p => simp [RollingTree.price]
  | sum prev next ih => exact one_le_mul_of_one_le_of_one_le (next.one_le_price h) (ih (2*h))
  | merge left right next ihl ihr =>
    exact one_le_mul_of_one_le_of_one_le (next.one_le_price h) (one_le_mul_of_one_le_of_one_le (ihl h) (ihr h))

lemma RollingTree.error_nonneg {p : Law} (tree : RollingTree p) (h : ℕ) : 0≤tree.error h := by
  induction tree generalizing h with
  | leaf p => simp [RollingTree.error]
  | sum prev next ih => exact add_nonneg (next.error_nonneg h) (ih (2*h))
  | merge left right next ihl ihr => exact add_nonneg (next.error_nonneg h) (add_nonneg (ihl h) (ihr h))

lemma compose_rolling_bound (X Y Z a b e f : ℝ) (ha : 1≤a) (hb : 1≤b) (he : 0≤e)
    (hX : X≤a*(Y+e)) (hY : Y≤b*(Z+f)) : X≤(a*b)*(Z+(e+f)) := by
  have ha' : 0≤a := zero_le_one.trans ha
  have H := mul_le_mul_of_nonneg_right hb he
  calc
    _ ≤ a*(b*(Z+f)+e) := hX.trans (mul_le_mul_of_nonneg_left (add_le_add_left hY _) ha')
    _ ≤ a*(b*(Z+f)+b*e) := mul_le_mul_of_nonneg_left (add_le_add_right (by simpa using H) _) ha'
    _ = _ := by ring

/-- Exact structural backward expansion. Pure sum recurses once at twice
half-exponent; merge recurses on both sources at the same exponent. -/
theorem RollingTree.expand {p : Law} (tree : RollingTree p) (h : ℕ) (v : Law) :
    jointIntegral (p.repeat h) v ≤ tree.price h*(jointIntegral (tree.folded h) v+tree.error h) := by
  induction tree generalizing h v with
  | leaf p => simp [RollingTree.price,RollingTree.error,RollingTree.folded]
  | @sum p prev next ih =>
    have H := next.transfer h v
    rw [joint_repeat_sum] at H
    exact compose_rolling_bound _ _ _ _ _ _ _ (next.one_le_price h) (prev.one_le_price (2*h))
      (next.error_nonneg h) H (ih (2*h) v)
  | @merge p q left right next ihl ihr =>
    have H := next.transfer h v
    rw [joint_repeat_pair] at H
    have HL := ihl h ((q.repeat h).combine v)
    have HR := ihr h ((left.folded h).combine v)
    rw [← joint_context_swap (left.folded h) (q.repeat h) v,
      ← joint_context_swap (left.folded h) (right.folded h) v,
      ← joint_combine (left.folded h) (right.folded h) v] at HR
    have HC := compose_rolling_bound _ _ _ _ _ _ _ (left.one_le_price h) (right.one_le_price h)
      (left.error_nonneg h) HL HR
    exact compose_rolling_bound _ _ _ _ _ _ _ (next.one_le_price h)
      (one_le_mul_of_one_le_of_one_le (left.one_le_price h) (right.one_le_price h))
      (next.error_nonneg h) H HC

/-- Explicit additive price: each actual retained level counts only
once at its true current exponent. -/
def RollingTree.linearPrice : {p : Law} → RollingTree p → ℕ → ℝ
  | _,.leaf _,_ => 0
  | _,.sum prev next,h => (2*(h:ℝ))*(next.eps+next.δ/next.s)+prev.linearPrice (2*h)
  | _,.merge left right next,h => (2*(h:ℝ))*(next.eps+next.δ/next.s)+(left.linearPrice h+right.linearPrice h)

lemma RetainedLevel.price_le_exp {M : Law} (r : RetainedLevel M) (h : ℕ) :
    r.price h≤Real.exp ((2*(h:ℝ))*(r.eps+r.δ/r.s)) := by
  have he : 0≤r.eps := by unfold RetainedLevel.eps; positivity
  have hd : 0≤r.δ/r.s := div_nonneg r.δpos r.spos.le
  unfold RetainedLevel.price
  have H (a : ℝ) (ha : 0≤a) : (1+a)^(2*h)≤Real.exp ((2*(h:ℝ))*a) := by
    calc
      _ ≤ Real.exp a^(2*h) := pow_le_pow_left₀ (by linarith) (by simpa [add_comm] using Real.add_one_le_exp a) _
      _ = _ := by rw [← Real.exp_natCast_mul,Nat.cast_mul,Nat.cast_ofNat]
  calc
    _ ≤ Real.exp ((2*(h:ℝ))*r.eps)*Real.exp ((2*(h:ℝ))*(r.δ/r.s)) :=
      mul_le_mul (H _ he) (H _ hd) (by positivity) (by positivity)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem RollingTree.price_le_exp {p : Law} (tree : RollingTree p) (h : ℕ) :
    tree.price h≤Real.exp (tree.linearPrice h) := by
  induction tree generalizing h with
  | leaf p => simp [RollingTree.price,RollingTree.linearPrice]
  | sum prev next ih =>
    simp only [RollingTree.price,RollingTree.linearPrice,Real.exp_add]
    exact mul_le_mul (next.price_le_exp h) (ih (2*h)) (zero_le_one.trans (prev.one_le_price _)) (by positivity)
  | merge left right next ihl ihr =>
    simp only [RollingTree.price,RollingTree.linearPrice,Real.exp_add]
    exact mul_le_mul (next.price_le_exp h)
      (mul_le_mul (ihl h) (ihr h) (zero_le_one.trans (right.one_le_price h)) (by positivity))
      (mul_nonneg (zero_le_one.trans (left.one_le_price h)) (zero_le_one.trans (right.one_le_price h))) (by positivity)
end
end MultiplicationBudget.RollingFourier
