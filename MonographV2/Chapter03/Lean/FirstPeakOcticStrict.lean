import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.GroupWithZero.Canonical

/-! The four companion scales on the first pencil. The positive normalized factors for the two directions are U,V. The degree-thirty and degree-twenty-nine target scales are Y,W. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Rates
set_option maxHeartbeats 1700000
set_option maxRecDepth 30000
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {U V Y W : Γ}

structure Frame (U V Y W : Γ) : Prop where
  yu : 0<Y
  yw : 0<W
  u : U<1
  v : V<1
  y : Y<1
  pair : V^2≤U
  base : Y^3≤U
  rank : W^2<Y
  third : W^2<U
  signal : W*Y≤U*V
  swap : U^2*W≤V

def front (U V Y W : Γ) := max U (max Y (max V W))
def odd (V W : Γ) := max V W

namespace Frame
variable (h : Frame U V Y W)
include h
theorem up : 0<U := (pow_pos h.yu 3).trans_le h.base

theorem vp : 0<V := by
  have m := (mul_pos h.yw h.yu).trans_le h.signal
  by_contra e
  rw [le_antisymm (not_lt.mp e) zero_le,mul_zero] at m
  exact lt_irrefl _ m

theorem w : W<1 := by
  by_contra e
  exact (h.third.trans h.u).not_ge (one_le_pow₀ (not_lt.mp e))

theorem small : front U V Y W<1 :=
  max_lt h.u (max_lt h.y (max_lt h.v h.w))

theorem signal_lt : W*Y<V := h.signal.trans_lt (mul_lt_of_lt_one_left h.vp h.u)

theorem vw : V*W<U := by
  rcases le_total W V with e|e
  · rcases e.eq_or_lt with z|z
    · rw [←z,←sq]
      exact h.third
    exact (mul_lt_mul_of_pos_left z h.vp).trans_le (by rw [←sq];exact h.pair)
  exact (mul_le_mul_of_nonneg_right e zero_le).trans_lt (by rw [←sq];exact h.third)

theorem odd_bound : odd V W^2≤U := by
  unfold odd
  rcases le_total V W with e|e
  · rw [max_eq_right e];exact h.third.le
  rw [max_eq_left e];exact h.pair

theorem cube : front U V Y W^3≤U := by
  have d : U^3≤U := (pow_le_pow_of_le_one zero_le h.u.le (by decide : 1≤3)).trans (pow_one _).le
  have e : odd V W^3≤U := (pow_le_pow_of_le_one zero_le
    (max_le h.v.le h.w.le) (by decide : 2≤3)).trans h.odd_bound
  unfold front
  rcases le_total (max Y (max V W)) U with r|r
  · rw [max_eq_left r];exact d
  rw [max_eq_right r]
  rcases le_total (max V W) Y with s|s
  · rw [max_eq_left s];exact h.base
  rw [max_eq_right s];exact e

theorem square_odd : front U V Y W^2*odd V W≤V := by
  rcases le_total W V with k|k
  · rw [odd,max_eq_left k]
    exact mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le h.small.le)
  rw [odd,max_eq_right k,front,max_eq_right k]
  rcases le_total (max Y W) U with d|d
  · rw [max_eq_left d];exact h.swap
  rw [max_eq_right d]
  rcases le_total W Y with e|e
  · rw [max_eq_left e,mul_comm]
    have l : Y^2≤Y := by rw [sq];exact mul_le_of_le_one_left zero_le h.y.le
    exact (mul_le_mul_of_nonneg_left l zero_le).trans h.signal_lt.le
  rw [max_eq_right e,mul_comm]
  exact (mul_le_mul_of_nonneg_left h.rank.le zero_le).trans h.signal_lt.le

theorem cube_odd : front U V Y W^3*odd V W≤U*V := by
  rcases le_total W V with e|e
  · rw [odd,max_eq_left e]
    exact mul_le_mul_of_nonneg_right h.cube zero_le
  rw [odd,max_eq_right e,front,max_eq_right e]
  rcases le_total (max Y W) U with a|a
  · rw [max_eq_left a,pow_succ' U 2,mul_assoc]
    exact mul_le_mul_of_nonneg_left h.swap zero_le
  rw [max_eq_right a,mul_comm]
  have y3 : Y^3≤Y :=
    (pow_le_pow_of_le_one zero_le h.y.le (by decide : 1≤3)).trans (pow_one _).le
  have w3 : W^3≤Y :=
    (pow_le_pow_of_le_one zero_le h.w.le (by decide : 2≤3)).trans h.rank.le
  suffices l : max Y W^3≤Y from
    (mul_le_mul_of_nonneg_left l zero_le).trans h.signal
  rcases le_total W Y with k|k
  · rw [max_eq_left k];exact y3
  rw [max_eq_right k];exact w3

#print axioms cube_odd
#print axioms up
#print axioms vp
#print axioms vw
#print axioms cube
#print axioms square_odd
end Frame
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Rates

/-! Nine strict inequalities account for every fourth-order remainder. The higher terms are covered by the same estimates after extracting the common odd scale. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Rates
set_option maxHeartbeats 1700000
set_option maxRecDepth 30000
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {U V Y W : Γ}

theorem from_bounds {R : Γ} (p : 0<R) (q : 0<W) (r : R<1) (w : W<R^3)
    (a : U<1) (b : V<1) (z : V^2≤U) (m : R^6≤U)
    (f : W*R^2≤U*V) (l : W*U^2≤V) : Frame U V (R^2) W := by
  have h : W^2<R^6 := by
    rw [show R^6=(R^3)^2 from pow_mul R 3 2]
    exact pow_lt_pow_left₀ w zero_le (by decide)
  refine ⟨pow_pos p _,q,a,b,pow_lt_one₀ zero_le r (by decide),z,?_,?_,h.trans_le m,f,?_⟩
  · rw [←pow_mul];exact m
  · exact h.trans_le (pow_le_pow_of_le_one zero_le r.le (by decide))
  rw [mul_comm]
  exact l

namespace Frame
variable (h : Frame U V Y W)
include h

theorem even :
    let d := front U V Y W
    U*d<U ∧ V^2*d<U ∧ V*W<U ∧ W^2<U ∧ d^5<U := by
  intro d
  refine ⟨mul_lt_of_lt_one_right h.up h.small,
    (mul_lt_of_lt_one_right (pow_pos h.vp _) h.small).trans_le h.pair,h.vw,h.third,?_⟩
  rw [show d^5=d^3*d^2 from pow_add d 3 2]
  exact (mul_le_mul_of_nonneg_right h.cube zero_le).trans_lt
    (mul_lt_of_lt_one_right h.up (pow_lt_one₀ zero_le h.small (by decide)))

theorem odd_rows :
    let d := front U V Y W
    V*d<V ∧ W*Y<V ∧ W^3<V ∧ d^4*odd V W<V := by
  intro d
  have p : W^3<W*Y := by
    rw [pow_succ' W 2]
    exact mul_lt_mul_of_pos_left h.rank h.yw
  refine ⟨mul_lt_of_lt_one_right h.vp h.small,h.signal_lt,p.trans h.signal_lt,?_⟩
  rw [show d^4=d^2*d^2 from pow_add d 2 2,mul_assoc]
  exact (mul_le_mul_of_nonneg_left h.square_odd zero_le).trans_lt
    (mul_lt_of_lt_one_left h.vp (pow_lt_one₀ zero_le h.small (by decide)))

theorem mixed :
    let d := front U V Y W
    U*V*d<U*V ∧ W*Y*d<U*V ∧ W^2*V<U*V ∧ W^3<U*V ∧ d^4*odd V W<U*V := by
  intro d
  have p := mul_pos h.up h.vp
  have s := mul_lt_of_lt_one_right p h.small
  refine ⟨s,(mul_le_mul_of_nonneg_right h.signal zero_le).trans_lt s,
    mul_lt_mul_of_pos_right h.third h.vp,?_,?_⟩
  · rw [pow_succ' W 2]
    exact (mul_lt_mul_of_pos_left h.rank h.yw).trans_le h.signal
  rw [pow_succ' d 3,mul_assoc]
  exact (mul_le_mul_of_nonneg_left h.cube_odd zero_le).trans_lt
    (mul_lt_of_lt_one_left p h.small)

#print axioms from_bounds
#print axioms even
#print axioms odd_rows
#print axioms mixed
end Frame
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Rates

/-! Four exponents record the two directional sizes and the even and odd target scales. The product property holds without assuming any relation among the four measures. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Rates
set_option maxHeartbeats 1700000
set_option maxRecDepth 30000
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {U V Y W : Γ}

structure Weight where
  a : ℕ
  b : ℕ
  y : ℕ
  w : ℕ
  deriving DecidableEq

namespace Weight
def join (p q : Weight) : Weight := ⟨p.a+q.a,p.b+q.b,p.y+q.y,p.w+q.w⟩
def value (U V Y W : Γ) (p : Weight) : Γ := U^p.a*V^p.b*Y^p.y*W^p.w

theorem value_join (p q : Weight) :
    value U V Y W (join p q)=value U V Y W p*value U V Y W q := by
  simp only [value,join,pow_add]
  ac_rfl

def ge (p q : Weight) := decide (q.a≤p.a ∧ q.b≤p.b ∧ q.y≤p.y ∧ q.w≤p.w)
def gt (p q : Weight) := ge p q && decide (p≠q)

theorem split {p q : Weight} (h : ge p q=true) : ∃ k, p=join q k := by
  simp only [ge,decide_eq_true_eq] at h
  refine ⟨⟨p.a-q.a,p.b-q.b,p.y-q.y,p.w-q.w⟩,?_⟩
  cases p
  cases q
  simp only [join] at *
  congr 1 <;> omega

variable (d : Frame U V Y W)
include d

theorem unit (p : Weight) : value U V Y W p≤1 := by
  unfold value
  exact (mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le d.w.le)).trans
    ((mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le d.y.le)).trans
      ((mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le d.v.le)).trans
        (pow_le_one₀ zero_le d.u.le)))

theorem mono {p q : Weight} (h : ge p q=true) : value U V Y W p≤value U V Y W q := by
  obtain ⟨k,rfl⟩ := split h
  rw [value_join]
  exact mul_le_of_le_one_right zero_le (unit d k)

theorem contraction (p : Weight) (hn : p≠⟨0,0,0,0⟩) :
    value U V Y W p≤front U V Y W := by
  unfold front
  by_cases h : 0<p.a
  · exact (mono d (q:=⟨1,0,0,0⟩) (by simp only [ge,decide_eq_true_eq];omega)).trans
      (by simp [value])
  by_cases k : 0<p.b
  · exact (mono d (q:=⟨0,1,0,0⟩) (by simp only [ge,decide_eq_true_eq];omega)).trans
      (by simp [value])
  by_cases l : 0<p.y
  · exact (mono d (q:=⟨0,0,1,0⟩) (by simp only [ge,decide_eq_true_eq];omega)).trans
      (by simp [value])
  have m : 0<p.w := by
    by_contra n
    apply hn
    cases p
    simp only at *
    congr 1 <;> omega
  exact (mono d (q:=⟨0,0,0,1⟩) (by simp only [ge,decide_eq_true_eq];omega)).trans
    (by simp [value])

theorem tail {p q : Weight} (h : gt p q=true) :
    value U V Y W p≤value U V Y W q*front U V Y W := by
  rw [gt,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨k,rfl⟩ := split h.1
  have n : k≠⟨0,0,0,0⟩ := by
    intro e
    apply h.2
    rw [e];cases q;rfl
  rw [value_join]
  exact mul_le_mul_of_nonneg_left (contraction d _ n) zero_le

#print axioms value_join
#print axioms split
#print axioms unit
#print axioms mono
#print axioms contraction
#print axioms tail
end Weight
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Rates

/-! A small Boolean support test for the even, odd and mixed remainders. Every accepted term is strictly below the row scale. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Rates
set_option maxHeartbeats 1700000
set_option maxRecDepth 30000
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {U V Y W : Γ}

inductive Kind
  | even
  | odd
  | mixed
  deriving DecidableEq

def goal (U V : Γ) : Kind → Γ
  | .even => U
  | .odd => V
  | .mixed => U*V

def test (p : Weight) : Kind → Bool
  | .even => p.gt ⟨1,0,0,0⟩ || p.gt ⟨0,2,0,0⟩ || p.ge ⟨0,1,0,1⟩ || p.ge ⟨0,0,0,2⟩
  | .odd => p.gt ⟨0,1,0,0⟩ || p.ge ⟨0,0,1,1⟩ || p.ge ⟨0,0,0,3⟩
  | .mixed => p.gt ⟨1,1,0,0⟩ || p.gt ⟨0,0,1,1⟩ || p.ge ⟨0,1,0,2⟩ || p.ge ⟨0,0,0,3⟩

theorem below (d : Frame U V Y W) {p : Weight} {k : Kind} (h : test p k=true) :
    Weight.value U V Y W p<goal U V k := by
  cases k <;> simp only [goal]
  · obtain ⟨a,b,c,e,_⟩ := d.even
    simp only [test,Bool.or_eq_true] at h
    rcases h with ((h|h)|h)|h
    · exact (Weight.tail d h).trans_lt (by simpa [Weight.value] using a)
    · exact (Weight.tail d h).trans_lt (by simpa [Weight.value] using b)
    · exact (Weight.mono d h).trans_lt (by simpa [Weight.value] using c)
    exact (Weight.mono d h).trans_lt (by simpa [Weight.value] using e)
  · obtain ⟨a,b,c,_⟩ := d.odd_rows
    simp only [test,Bool.or_eq_true] at h
    rcases h with (h|h)|h
    · exact (Weight.tail d h).trans_lt (by simpa [Weight.value] using a)
    · exact (Weight.mono d h).trans_lt (by simpa [Weight.value,mul_comm W Y] using b)
    exact (Weight.mono d h).trans_lt (by simpa [Weight.value] using c)
  obtain ⟨a,b,c,e,_⟩ := d.mixed
  simp only [test,Bool.or_eq_true] at h
  rcases h with ((h|h)|h)|h
  · exact (Weight.tail d h).trans_lt (by simpa [Weight.value] using a)
  · exact (Weight.tail d h).trans_lt (by simpa [Weight.value,mul_comm W Y] using b)
  · exact (Weight.mono d h).trans_lt (by simpa [Weight.value,mul_comm (W^2) V] using c)
  exact (Weight.mono d h).trans_lt (by simpa [Weight.value] using e)

def tag : ℕ → Weight
  | 1 | 3 | 9 => ⟨1,0,0,0⟩
  | 2 | 4 | 10 => ⟨0,1,0,0⟩
  | 11 => ⟨0,0,1,0⟩
  | 12 => ⟨0,0,0,1⟩
  | 13 => ⟨1,1,0,0⟩
  | 14 => ⟨0,0,2,0⟩
  | 15 => ⟨0,0,2,1⟩
  | 16 => ⟨0,0,3,0⟩
  | 17 => ⟨0,0,3,1⟩
  | 18 => ⟨0,0,4,0⟩
  | _ => ⟨0,0,0,0⟩

def weight : List ℕ → Weight
  | [] => ⟨0,0,0,0⟩
  | i::l => (tag i).join (weight l)

def product {K : Type} [Monoid K] (x : ℕ → K) : List ℕ → K
  | [] => 1
  | i::l => x i*product x l

theorem product_le {K : Type} [Monoid K] (v : K →* Γ) (x : ℕ → K)
    (h : ∀ i, v (x i)≤Weight.value U V Y W (tag i)) :
    ∀ l, v (product x l)≤Weight.value U V Y W (weight l)
  | [] => by simp [weight,product,Weight.value]
  | i::l => by
    rw [product,map_mul,weight,Weight.value_join]
    exact mul_le_mul (h i) (product_le v x h l) zero_le zero_le

#print axioms below
#print axioms product_le
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Rates
