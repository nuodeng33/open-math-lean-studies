import SecondPoleLinkPeakExtraWeight
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import SecondPoleLinkPeakExtraPolynomial

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
noncomputable section
set_option maxHeartbeats 1800000
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {δ U V A B M L : Γ} {x y p q r s : K}

def speed (M A : Γ) := max M (M*A^2)

/-- Retaining one more layer at each of the four congruence classes is
sufficient even when both original directions are below the label scale. -/
theorem aperture (a : 0<A) (_b : 0<B) (m : 0<M) (sm : M<1) (sz : L<1)
    (pair : L≤A*B) (label : M*L≤A) (weak : M≤B) (cubic : M*A^2≤B)
    (narrow : M*A^2<1) :
    let U := max A L
    let V := max 1 B
    let δ := speed M A
    0<U ∧ 0<V ∧ 0<δ ∧ δ<1 ∧ M≤δ ∧ M*U^2≤δ ∧ δ*U*V≤A*B := by
  let δ := speed M A
  dsimp only
  have k : M≤δ := le_max_left _ _
  have l : δ≤B := max_le weak cubic
  have d : δ<1 := max_lt sm narrow
  refine ⟨a.trans_le (le_max_left _ _),zero_lt_one.trans_le (le_max_left _ _),m.trans_le k,
    d,k,?_,?_⟩
  · rcases max_choice A L with e|e
    · rw [e]
      exact le_max_right _ _
    rw [e]
    exact (mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le sz.le)).trans k
  rcases le_or_gt L A with e|e
  · rw [max_eq_left e,mul_comm δ,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ zero_le
    rcases max_choice (1:Γ) B with f|f
    · rw [f,mul_one]
      exact l
    rw [f]
    exact mul_le_of_le_one_left zero_le d.le
  have c : speed M A=M :=
    max_eq_left (mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le (e.trans sz).le))
  rw [max_eq_right e.le,c]
  rcases max_choice (1:Γ) B with f|f
  · rw [f,mul_one]
    exact (mul_le_of_le_one_left zero_le sm.le).trans pair
  rw [f]
  exact mul_le_mul_of_nonneg_right label zero_le

/-- At a fixed speed and width, store the principal term p and the
first correction r. The error is strictly smaller than δ times the width. -/
structure Line (v : Valuation K Γ) (δ U : Γ) (x p r : K) : Prop where
  main : v p≤U
  linear : v r≤δ*U
  rest : v (x-p-r)<δ*U
  tight : v (x-p-r)≤δ*(δ*U)

namespace Line

theorem core (hd : 0<δ) (hu : 0<U) (e : v x≤U) : Line v δ U x x 0 := by
  refine ⟨e,by rw [map_zero];exact zero_le,?_,by rw [sub_self,sub_zero,map_zero];exact zero_le⟩
  rw [sub_self,sub_zero,map_zero]
  exact mul_pos hd hu

theorem second (e : v x<δ*U) (f : v x≤δ*(δ*U)) : Line v δ U x 0 0 := by
  exact ⟨by rw [map_zero];exact zero_le,by rw [map_zero];exact zero_le,
    by rwa [sub_zero,sub_zero],by rwa [sub_zero,sub_zero]⟩

theorem step (hd : 0<δ) (hu : 0<U) (e : v x≤δ*U) : Line v δ U x 0 x := by
  refine ⟨by rw [map_zero];exact zero_le,e,?_,by rw [sub_zero,sub_self,map_zero];exact zero_le⟩
  rw [sub_zero,sub_self,map_zero]
  exact mul_pos hd hu

theorem delta (h : Line v δ U x p r) : v (x-p)≤δ*U := by
  have t := v.map_add_le h.rest.le h.linear
  rwa [sub_add_cancel] at t

theorem bound (h : Line v δ U x p r) (hd : δ≤1) : v x≤U := by
  have t := v.map_add_le (h.delta.trans (mul_le_of_le_one_left zero_le hd)) h.main
  rwa [sub_add_cancel] at t

theorem add (h : Line v δ U x p r) (k : Line v δ U y q s) :
    Line v δ U (x+y) (p+q) (r+s) := by
  refine ⟨v.map_add_le h.main k.main,v.map_add_le h.linear k.linear,?_,?_⟩ <;>
    rw [show x+y-(p+q)-(r+s)=(x-p-r)+(y-q-s) by ring]
  · exact v.map_add_lt h.rest k.rest
  exact v.map_add_le h.tight k.tight

theorem sub (h : Line v δ U x p r) (k : Line v δ U y q s) :
    Line v δ U (x-y) (p-q) (r-s) := by
  refine ⟨v.map_sub_le h.main k.main,v.map_sub_le h.linear k.linear,?_,?_⟩ <;>
    rw [show x-y-(p-q)-(r-s)=(x-p-r)-(y-q-s) by ring]
  · exact v.map_sub_lt h.rest k.rest
  exact v.map_sub_le h.tight k.tight

theorem pos (h : Line v δ U x p r) : 0<δ*U := zero_le.trans_lt h.rest

theorem width (h : Line v δ U x p r) : 0<U :=
  pos_of_ne_zero (fun e=>h.pos.ne' (by rw [e,mul_zero]))

theorem mul (h : Line v δ U x p r) (k : Line v δ V y q s)
    (hd : δ<1) : Line v δ (U*V) (x*y) (p*q) (p*s+r*q) := by
  have hq : v (p*s)≤δ*(U*V) := by
    rw [map_mul,mul_left_comm δ]
    exact mul_le_mul h.main k.linear zero_le zero_le
  have hr : v (r*q)≤δ*(U*V) := by
    rw [map_mul,←mul_assoc]
    exact mul_le_mul h.linear k.main zero_le zero_le
  have e : v (x*y-p*q-(p*s+r*q))≤δ*(δ*(U*V)) := by
    rw [show x*y-p*q-(p*s+r*q)=(x-p-r)*y+p*(y-q-s)+r*(y-q) by ring]
    apply v.map_add_le
    · apply v.map_add_le
      · rw [map_mul]
        exact (mul_le_mul h.tight (k.bound hd.le) zero_le zero_le).trans_eq (by ac_rfl)
      rw [map_mul]
      exact (mul_le_mul h.main k.tight zero_le zero_le).trans_eq (by ac_rfl)
    rw [map_mul]
    exact (mul_le_mul h.linear k.delta zero_le zero_le).trans_eq (by ac_rfl)
  have t : 0<δ*(U*V) := by rw [←mul_assoc];exact mul_pos h.pos k.width
  exact ⟨by rw [map_mul];exact mul_le_mul h.main k.main zero_le zero_le,v.map_add_le hq hr,
    e.trans_lt (mul_lt_of_lt_one_left t hd),e⟩

theorem push (h : Line v δ U x p r) (hd : δ<1) (t : 0<δ*V) {μ : K} (k : v μ*U≤δ*V) :
    Line v δ V (μ*x) 0 (μ*p) := by
  have b : v (μ*p)≤δ*V := by
    rw [map_mul]
    exact (mul_le_mul_of_nonneg_left h.main zero_le).trans k
  have e : v (μ*x-0-μ*p)≤δ*(δ*V) := by
    rw [sub_zero,←mul_sub,map_mul]
    refine (mul_le_mul_of_nonneg_left h.delta zero_le).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left k zero_le
  exact ⟨by rw [map_zero];exact zero_le,b,e.trans_lt (mul_lt_of_lt_one_left t hd),e⟩

theorem adjust (h : Line v δ U x p r) {a b c : K} (e : a=x) (f : b=p) (g : c=r) :
    Line v δ U a b c := by rwa [e,f,g]

#print axioms core
#print axioms second
#print axioms step
#print axioms delta
#print axioms bound
#print axioms add
#print axioms sub
#print axioms pos
#print axioms width
#print axioms mul
#print axioms push
#print axioms adjust
end Line
#print axioms speed
#print axioms aperture
#print axioms Line
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
noncomputable section
set_option maxHeartbeats 3300000
set_option maxRecDepth 18000
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {μ : K} {δ U V : Γ} {x y p q r s : K} {m n : ℕ}


def layer (n : ℕ) : ℕ := n/4-(if n%4=1 then 1 else 0)

def width (U V : Γ) (n : ℕ) : Γ :=
  if n%4=0 then 1 else if n%4=1 then U*V else if n%4=2 then U else V

structure Scale (v : Valuation K Γ) (μ : K) (δ U V : Γ) : Prop where
  left : 0<U
  right : 0<V
  pos : 0<δ
  small : δ<1
  mu : v μ≤δ
  pair : v μ*U^2≤δ
  num : ∀ j : ℕ, j≠0 → v (j:K)=1

theorem Scale.pos_width (h : Scale v μ δ U V) (n : ℕ) : 0<width U V n := by
  unfold width
  split
  · exact zero_lt_one
  split
  · exact mul_pos h.left h.right
  split
  · exact h.left
  exact h.right

structure Mark (v : Valuation K Γ) (μ : K) (δ U V : Γ) (n : ℕ) (x p r : K) : Prop where
  line : Line v δ (width U V n) (μ^(layer n)*x) p (μ*r)

namespace Mark

theorem main (h : Scale v μ δ U V) (e : v (μ^(layer n)*x)≤width U V n) :
    Mark v μ δ U V n x (μ^(layer n)*x) 0 := by
  constructor
  rw [mul_zero]
  exact Line.core h.pos (h.pos_width n) e

theorem middle (h : Scale v μ δ U V) (l : layer n=1) (e : v x≤width U V n) :
    Mark v μ δ U V n x 0 x := by
  constructor
  rw [l,pow_one]
  exact Line.step h.pos (h.pos_width n) (by
    rw [map_mul];exact mul_le_mul h.mu e zero_le zero_le)

theorem last (h : Scale v μ δ U V) (l : 2≤layer n) (e : v x≤width U V n) :
    Mark v μ δ U V n x 0 0 := by
  constructor
  rw [mul_zero]
  refine Line.second ?_ ?_
  · rw [map_mul,map_pow]
    have k : v μ^layer n<δ := by
      have t := pow_le_pow_of_le_one zero_le (h.mu.trans h.small.le) l
      refine t.trans_lt ((pow_le_pow_left₀ zero_le h.mu 2).trans_lt ?_)
      rw [sq]
      exact mul_lt_of_lt_one_left h.pos h.small
    exact (mul_le_mul_of_nonneg_left e zero_le).trans_lt (mul_lt_mul_of_pos_right k (h.pos_width n))
  rw [map_mul,map_pow,←mul_assoc,←sq]
  exact mul_le_mul ((pow_le_pow_of_le_one zero_le (h.mu.trans h.small.le) l).trans
    (pow_le_pow_left₀ zero_le h.mu 2)) e zero_le zero_le

theorem add (h : Mark v μ δ U V n x p r) (k : Mark v μ δ U V n y q s) :
    Mark v μ δ U V n (x+y) (p+q) (r+s) := by
  constructor
  rw [mul_add,mul_add]
  exact h.line.add k.line

theorem sub (h : Mark v μ δ U V n x p r) (k : Mark v μ δ U V n y q s) :
    Mark v μ δ U V n (x-y) (p-q) (r-s) := by
  constructor
  rw [mul_sub,mul_sub]
  exact h.line.sub k.line

theorem times (h : Mark v μ δ U V n x p r) {a : K} (e : v a=1) :
    Mark v μ δ U V n (a*x) (a*p) (a*r) := by
  obtain ⟨b,c,d,f⟩ := h.line
  constructor
  constructor
  · rw [map_mul,e,one_mul]
    exact b
  · rw [mul_left_comm,map_mul,e,one_mul]
    exact c
  · rw [mul_left_comm _ a x,mul_left_comm μ a r,←mul_sub,←mul_sub,map_mul,e,one_mul]
    exact d
  rw [mul_left_comm _ a x,mul_left_comm μ a r,←mul_sub,←mul_sub,map_mul,e,one_mul]
  exact f

theorem divide (h : Mark v μ δ U V n x p r) {a : K} (e : v a=1) :
    Mark v μ δ U V n (x/a) (p/a) (r/a) := by
  simp only [div_eq_inv_mul]
  exact h.times (by rw [map_inv₀,e,inv_one])

theorem mul (h : Mark v μ δ U V m x p r) (k : Mark v μ δ U V n y q s)
    (b : Scale v μ δ U V) (l : layer (m+n)=layer m+layer n)
    (c : m%4=0 ∨ n%4=0 ∨ (m%4=2 ∧ n%4=3) ∨ (m%4=3 ∧ n%4=2)) :
    Mark v μ δ U V (m+n) (x*y) (p*q) (p*s+r*q) := by
  have w : width U V (m+n)=width U V m*width U V n := by
    rcases c with e|e|⟨e,f⟩|⟨e,f⟩
    · have a : (m+n)%4=n%4 := by omega
      simp [width,e,a]
    · have a : (m+n)%4=m%4 := by omega
      simp [width,e,a]
    · have a : (m+n)%4=1 := by omega
      norm_num [width,e,f,a]
    have a : (m+n)%4=1 := by omega
    norm_num [width,e,f,a,mul_comm]
  constructor
  rw [w,l,pow_add]
  apply (h.line.mul k.line b.small).adjust
  · ring
  · rfl
  ring

theorem cross (h : Mark v μ δ U V m x p r) (k : Mark v μ δ U V n y q s)
    (b : Scale v μ δ U V) (l : layer (m+n)=layer m+layer n+1)
    (c : (m%4=2 ∧ n%4=2) ∨ (m%4=1 ∧ n%4=2) ∨ (m%4=2 ∧ n%4=1)) :
    Mark v μ δ U V (m+n) (x*y) 0 (p*q) := by
  have w : v μ*(width U V m*width U V n)≤δ*width U V (m+n) := by
    rcases c with ⟨e,f⟩|⟨e,f⟩|⟨e,f⟩
    · have a : (m+n)%4=0 := by omega
      simpa [width,e,f,a,sq] using b.pair
    · have a : (m+n)%4=3 := by omega
      have t := mul_le_mul_of_nonneg_right b.pair (show 0≤V from zero_le)
      simpa [width,e,f,a,sq,mul_left_comm,mul_assoc,mul_comm] using t
    have a : (m+n)%4=3 := by omega
    have t := mul_le_mul_of_nonneg_right b.pair (show 0≤V from zero_le)
    simpa [width,e,f,a,sq,mul_left_comm,mul_assoc,mul_comm] using t
  constructor
  rw [l,pow_succ,pow_add]
  apply ((h.line.mul k.line b.small).push b.small (mul_pos b.pos (b.pos_width _)) w).adjust
  · ring
  · rfl
  rfl

theorem adjust (h : Mark v μ δ U V n x p r) {x' p' r' : K}
    (a : x'=x) (b : p'=p) (c : r'=r) : Mark v μ δ U V n x' p' r' := by
  rwa [a,b,c]

#print axioms main
#print axioms middle
#print axioms last
#print axioms add
#print axioms sub
#print axioms times
#print axioms divide
#print axioms mul
#print axioms cross
#print axioms adjust
end Mark
#print axioms Mark
#print axioms Scale.pos_width
#print axioms Scale
#print axioms width
#print axioms layer
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 22000
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {μ : K} {δ I J : Γ}
    {x : Upper.Raw K} {Y T V W P L Q O : ℕ→K}


def label (x : Upper.Raw K) (j : Fin 31) :=
  if j.val/2%2=1 then x.y j*x.z else x.y j

structure Data (v : Valuation K Γ) (μ : K) (δ I J : Γ) (x : Upper.Raw K)
    (Y T V W P L : ℕ→K) : Prop where
  scale : Scale v μ δ I J
  source : Upper.Source x Y T V W P L
  z : v x.z≤I
  a : v x.a≤I
  b : v x.b≤J
  d : v (μ*x.d)≤1
  f : v (μ*x.f)≤I
  g : v (μ*x.g)≤J
  e : v (μ*x.e)≤I*J
  one : 1≤J
  target : ∀ j, v (x.y j)≤1
  eq : ∀ j : Fin 31, Y j.val=label x j

namespace Data
variable (h : Data v μ δ I J x Y T V W P L)
include h

theorem two : v 2=1 := by
  simpa only [Nat.cast_ofNat] using h.scale.num 2 (by decide)

theorem three : v 3=1 := by
  simpa only [Nat.cast_ofNat] using h.scale.num 3 (by decide)

theorem four : v 4=1 := by
  simpa only [Nat.cast_ofNat] using h.scale.num 4 (by decide)

theorem factor : v (3/8:K)=1 := by
  have e : v 8=1 := by simpa only [Nat.cast_ofNat] using h.scale.num 8 (by decide)
  rw [map_div₀,h.three,e,div_one]

theorem target_size (j : Fin 31) : v (label x j)≤width I J (32-j.val) := by
  have lt := j.isLt
  unfold label
  split
  · rename_i e
    have z : v (x.y j*x.z)≤I := by
      rw [map_mul]
      exact (mul_le_of_le_one_left zero_le (h.target j)).trans h.z
    rcases (show (32-j.val)%4=1 ∨ (32-j.val)%4=2 by omega) with r|r
    · rw [show width I J (32-j.val)=I*J by simp [width,r]]
      exact z.trans (le_mul_of_one_le_right zero_le h.one)
    rw [show width I J (32-j.val)=I by simp [width,r]]
    exact z
  rename_i e
  rcases (show (32-j.val)%4=0 ∨ (32-j.val)%4=3 by omega) with r|r
  · rw [show width I J (32-j.val)=1 by simp [width,r]]
    exact h.target j
  rw [show width I J (32-j.val)=J by simp [width,r]]
  exact (h.target j).trans h.one

theorem tag (j : Fin 31) :
    Mark v μ δ I J (32-j.val) (Y j.val)
      (if layer (32-j.val)=0 then label x j else 0)
      (if layer (32-j.val)=1 then label x j else 0) := by
  rw [h.eq]
  have s := h.target_size j
  rcases (show layer (32-j.val)=0 ∨ layer (32-j.val)=1 ∨ 2≤layer (32-j.val) by omega) with r|r|r
  · have t : v (μ^layer (32-j.val)*label x j)≤width I J (32-j.val) :=
      by rwa [r,pow_zero,one_mul]
    have u := Mark.main h.scale t
    rw [r,pow_zero,one_mul] at u
    rw [r,ite_eq_left rfl,ite_eq_right zero_ne_one]
    exact u
  · rw [r,ite_eq_right one_ne_zero,ite_eq_left rfl]
    exact Mark.middle h.scale r s
  rw [ite_eq_right (by omega : layer (32-j.val)≠0),ite_eq_right (by omega : layer (32-j.val)≠1)]
  exact Mark.last h.scale r s

theorem t2 : Mark v μ δ I J 2 (T 10) (3/8*x.y 30*x.z+x.a) 0 := by
  rw [h.source.raw2]
  constructor
  rw [show layer 2=0 by decide,pow_zero,one_mul,mul_zero]
  apply Line.core h.scale.pos (h.scale.pos_width 2)
  apply v.map_add_le _ h.a
  rw [map_mul,map_mul,h.factor,one_mul]
  exact (mul_le_of_le_one_left zero_le (h.target 30)).trans h.z

theorem t3 : Mark v μ δ I J 3 (T 9) (3/8*x.y 29+x.b) 0 := by
  rw [h.source.raw3]
  constructor
  rw [show layer 3=0 by decide,pow_zero,one_mul,mul_zero]
  apply Line.core h.scale.pos (h.scale.pos_width 3)
  apply v.map_add_le _ h.b
  rw [map_mul,h.factor,one_mul]
  exact (h.target 29).trans h.one

theorem t4 : Mark v μ δ I J 4 (T 8) (μ*x.d) 0 := by
  rw [h.source.raw4]
  constructor
  rw [show layer 4=1 by decide,pow_one,mul_zero]
  exact Line.core h.scale.pos (h.scale.pos_width 4) h.d

theorem p9 : Mark v μ δ I J 9 (P 11) (μ*x.e) 0 := by
  rw [h.source.p9]
  constructor
  rw [show layer 9=1 by decide,pow_one,mul_zero]
  exact Line.core h.scale.pos (h.scale.pos_width 9) h.e

theorem p10 : Mark v μ δ I J 10 (P 10) 0 0 := by
  rw [h.source.p10]
  constructor
  rw [mul_zero,mul_zero]
  exact Line.core h.scale.pos (h.scale.pos_width 10) (by rw [map_zero];exact zero_le)

theorem l6 : Mark v μ δ I J 6 (L 6) (μ*x.f) 0 := by
  rw [h.source.l6]
  constructor
  rw [show layer 6=1 by decide,pow_one,mul_zero]
  exact Line.core h.scale.pos (h.scale.pos_width 6) h.f

theorem l7 : Mark v μ δ I J 7 (L 5) (μ*x.g) 0 := by
  rw [h.source.l7]
  constructor
  rw [show layer 7=1 by decide,pow_one,mul_zero]
  exact Line.core h.scale.pos (h.scale.pos_width 7) h.g

#print axioms two
#print axioms three
#print axioms four
#print axioms factor
#print axioms target_size
#print axioms tag
#print axioms t2
#print axioms t3
#print axioms t4
#print axioms p9
#print axioms p10
#print axioms l6
#print axioms l7
end Data
#print axioms label
#print axioms Data
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
