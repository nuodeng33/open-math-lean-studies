import FirstPolePrefix
import Mathlib.RingTheory.Valuation.Basic

/-! The two leading remainders have residues three times the corresponding
coefficients of the twelfth degree factor. No lower coefficient is bounded here. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Six
noncomputable section
set_option maxHeartbeats 1550000
set_option maxRecDepth 18000

section
variable {R : Type} [CommRing R] {Y T : Six R} {U V : R}

theorem equations.scale (h : equations Y T U V) (r : R) :
    equations (atScale Y r) (atScale T r) (r^6*U) (r^7*V) := by
  dsimp only [equations,atScale] at h ⊢
  obtain ⟨e,f,g⟩ := h
  refine ⟨?_,?_,?_⟩
  · linear_combination r^5*e
  · linear_combination r^6*f
  · linear_combination r^7*g

variable {S : Type} [CommRing S]
def send (i : R →+* S) (T : Six R) : Six S :=
  ⟨i T.a,i T.b,i T.d,i T.z,i T.f,i T.g⟩

theorem equations.send_to (h : equations Y T U V) (i : R →+* S) :
    equations (send i Y) (send i T) (i U) (i V) := by
  obtain ⟨e,f,g⟩ := h
  dsimp only [equations,send]
  refine ⟨?_,?_,?_⟩
  · simpa only [map_add,map_mul,map_sub,map_ofNat] using congrArg i e
  · simpa only [map_add,map_mul,map_sub,map_ofNat] using congrArg i f
  · simpa only [map_add,map_mul,map_sub,map_ofNat] using congrArg i g
end

variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) {Y T : Six K} {U V : K}

def tiny (Y : Six K) := v Y.a<1 ∧ v Y.b<1 ∧ v Y.d<1 ∧ v Y.z<1 ∧ v Y.f<1 ∧ v Y.g<1
def bounded (Y : Six K) := v Y.a≤1 ∧ v Y.b≤1 ∧ v Y.d≤1 ∧ v Y.z≤1 ∧ v Y.f≤1 ∧ v Y.g≤1

lemma times_small {x y : K} (a : v x ≤ 1) (b : v y < 1) : v (x*y)<1 := by
  rw [map_mul]
  exact ((mul_le_mul_of_nonneg_right a (zero_le : 0 ≤ v y)).trans_eq (one_mul _)).trans_lt b

lemma small_times {x y : K} (a : v x < 1) (b : v y ≤ 1) : v (x*y)<1 := by
  rw [mul_comm]
  exact times_small v b a

lemma times_bounded {x y : K} (a : v x ≤ 1) (b : v y ≤ 1) : v (x*y)≤1 := by
  rw [map_mul]
  exact ((mul_le_mul_of_nonneg_right a (zero_le : 0 ≤ v y)).trans_eq (one_mul _)).trans b

theorem scaled_target (h : bounded v Y) {r : K} (hr : v r < 1) :
    tiny v (atScale Y r) := by
  have lt (n : ℕ) (hn : 0<n) : v (r^n) < 1 := by
    rw [map_pow]
    exact pow_lt_one₀ zero_le hr hn.ne'
  obtain ⟨a,b,d,z,f,g⟩ := h
  exact ⟨small_times v (lt 2 (by decide)) a,small_times v (lt 3 (by decide)) b,
    small_times v (lt 4 (by decide)) d,small_times v (lt 5 (by decide)) z,
    small_times v (lt 6 (by decide)) f,small_times v (lt 7 (by decide)) g⟩

theorem leading_remainders (h : equations Y T U V) (hy : tiny v Y)
    (h₂ : v 2 ≤ 1) (h₃ : v 3 = 1) (ha : v T.a < 1) (hb : v T.b < 1)
    (hd : v T.d ≤ 1) :
    v T.z < 1 ∧ v (U - 3*T.f) < 1 ∧ v (V - 3*T.g) < 1 := by
  let A := Y.a-2*T.a
  let B := Y.b-2*T.b
  let C := Y.d-2*A*T.a-T.a*T.a-2*T.d
  let G := T.a-A
  let H := T.b-B
  let I := T.d-A*G-C
  let D := T.z-A*H-B*G
  obtain ⟨ya,yb,yd,yz,yf,yg⟩ := hy
  have sa : v A<1 := v.map_sub_lt ya (times_small v h₂ ha)
  have sb : v B<1 := v.map_sub_lt yb (times_small v h₂ hb)
  have sc : v C≤1 := v.map_sub_le (v.map_sub_le (v.map_sub_le yd.le
    (times_bounded v (times_bounded v h₂ sa.le) ha.le))
    (times_bounded v ha.le ha.le)) (times_bounded v h₂ hd)
  have sg : v G<1 := v.map_sub_lt ha sa
  have sh : v H<1 := v.map_sub_lt hb sb
  have si : v I≤1 := v.map_sub_le (v.map_sub_le hd (times_bounded v sa.le sg.le)) sc
  obtain ⟨e,f,g⟩ := h
  have sz : v T.z<1 := by
    have he : v (3*T.z)<1 := by
      rw [e]
      exact v.map_add_lt (v.map_add_lt (v.map_sub_lt (v.map_sub_lt (v.map_sub_lt yz
        (times_small v (times_bounded v h₂ sa.le) hb))
        (times_small v (times_bounded v h₂ sb.le) ha))
        (times_small v (times_bounded v h₂ ha.le) hb))
        (times_small v sa.le sh)) (times_small v sb.le sg)
    rwa [map_mul,h₃,one_mul] at he
  have sd : v D<1 :=
    v.map_sub_lt (v.map_sub_lt sz (times_small v sa.le sh)) (times_small v sb.le sg)
  refine ⟨sz,?_,?_⟩
  · rw [f,add_sub_cancel_left]
    refine v.map_sub_lt (v.map_sub_lt (v.map_sub_lt (v.map_sub_lt ?_ yf)
      (small_times v sa si)) (times_small v sb.le sh)) (times_small v sc sg)
    refine v.map_add_lt (v.map_add_lt (v.map_add_lt (v.map_add_lt (v.map_add_lt
      ?_ ?_) ?_) ?_) ?_) ?_
    · exact times_small v (times_bounded v sa.le ha.le) ha
    · exact small_times v (times_small v h₂ sa) hd
    · exact times_small v (times_bounded v h₂ sb.le) hb
    · exact times_small v (times_bounded v h₂ sc) ha
    · exact small_times v (times_small v h₂ ha) hd
    · exact times_small v hb.le hb
  · rw [g,add_sub_cancel_left]
    refine v.map_sub_lt (v.map_sub_lt (v.map_sub_lt (v.map_sub_lt ?_ yg)
      (small_times v sb si)) (times_small v sc sh)) (times_small v sd.le sg)
    refine v.map_add_lt (v.map_add_lt (v.map_add_lt (v.map_add_lt (v.map_add_lt
      (v.map_add_lt (v.map_add_lt ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_
    · exact times_small v (times_bounded v (times_bounded v h₂ sa.le) ha.le) hb
    · exact times_small v (times_bounded v sb.le ha.le) ha
    · exact times_small v (times_bounded v h₂ sa.le) sz
    · exact small_times v (times_small v h₂ sb) hd
    · exact times_small v (times_bounded v h₂ sc) hb
    · exact times_small v (times_bounded v h₂ sd.le) ha
    · exact times_small v (times_bounded v h₂ ha.le) sz
    · exact small_times v (times_small v h₂ hb) hd

#print axioms equations.scale
#print axioms equations.send_to
#print axioms scaled_target
#print axioms leading_remainders
end
end MultiplicationBudget.BReflection.GeometricMass.Six
