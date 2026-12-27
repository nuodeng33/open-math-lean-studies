import SecondPoleLinkPeakExtraRemainders
import SecondPoleLinkPeakExtraCoefficients2
import SecondPoleLinkPeakExtraFinalView3

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Front
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 17000
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
variable {v : Valuation K Γ} {F C : Γ} {x : Upper.Raw K} {Y T V W P L : ℕ→K}

def adjustedO (Y O : ℕ→K) := O 7-Y 30/4*O 9-Y 29/4*O 10
def adjustedE (Y V : ℕ→K) := V 4-Y 30/4*V 6
def adjustedU (Y T _V _W P : ℕ→K) :=
  -P 5+P 11*T 6+Y 30/4*(P 7-P 11*T 8)+Y 29/4*P 8
def adjustedV (Y P : ℕ→K) := -P 6+Y 30/4*P 8

theorem cost_final {M A B : Γ} (h : Rate M A B F) :
    M^9*width F (cost M B F) 15≤B^3 ∧ M^9*width F (cost M B F) 14<A^3 := by
  change M^9*(max 1 (B^3/(M^6*F^4))*F^6)≤B^3 ∧ M^9*F^7<A^3
  constructor
  · rcases max_choice (1:Γ) (B^3/(M^6*F^4)) with e|e
    · have r : M^3*F^2≤B := by
        rw [show M^3*F^2=M*(M*F)^2 by simp only [pow_succ,pow_zero];ac_rfl]
        exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le h.mid _) zero_le).trans h.last
      rw [e,one_mul,show M^9*F^6=(M^3*F^2)^3 by simp only [pow_succ,pow_zero];ac_rfl]
      exact pow_le_pow_left₀ zero_le r _
    rw [e,show M^9*(B^3/(M^6*F^4)*F^6)=B^3*(M^3*F^2) by
      rw [div_mul_eq_mul_div,←mul_div_assoc,div_eq_iff (mul_pos (pow_pos h.pos 6) (pow_pos h.fpos 4)).ne']
      simp only [pow_succ,pow_zero]
      ac_rfl]
    exact mul_le_of_le_one_right zero_le h.small.le
  rw [show M^9*F^7=(M*F)^3*(M^3*F^2)^2 by simp only [pow_succ,pow_zero];ac_rfl]
  exact (mul_lt_of_lt_one_right (pow_pos (mul_pos h.pos h.fpos) _)
    (pow_lt_one₀ zero_le h.small (by decide))).trans_le (pow_le_pow_left₀ zero_le h.mid _)

theorem corrected [CharZero K] {μ : K} {A B : Γ} {Q O : ℕ→K}
    (h : Inputs v F (cost (v μ) B F) x Y T V W P L) (k : Relation Y T Q O)
    (m : Rate (v μ) A B F) :
    Upper.Decays v μ 5 (A*B) (adjustedO Y O) ∧
    v (μ*adjustedE Y V)<1 ∧
    Upper.Decays v μ 3 B (adjustedU Y T V W P-(-( -x.y 29/8)*x.f^2/3)) ∧
    Upper.Decays v μ 3 A (adjustedV Y P) := by
  let D := cost (v μ) B F
  have h4 : v 4=1 := by rw [show (4:K)=2*2 by norm_num,map_mul,h.two,one_mul]
  have yy : Trace v F D 2 (Y 30/4) (0/4) := (h.y 30 (by decide)).div_const 4 h4
  have ww : Trace v F D 3 (Y 29/4) (x.y 29/4) := (h.y 29 (by decide)).div_const 4 h4
  obtain ⟨q0,q1⟩ := cost_final m
  refine ⟨?_,?_,?_,?_⟩
  · have e := ((k.o25 h).sub (yy.mul (k.o23 h) (by decide))).sub (ww.mul (k.o22 h) (by decide))
    exact interior e m.odd_next
  · have u := h.v4.sub (yy.mul h.v2 (by decide))
    by_contra! p
    have b : 1≤v (μ*adjustedE Y V)^3 := one_le_pow₀ p
    rw [map_mul,mul_pow] at b
    exact m.small.not_ge (b.trans (mul_le_mul_of_nonneg_left u.bound zero_le))
  · have u := ((h.p15.neg.add (h.p9.mul h.t6 (by decide))).add
      (yy.mul (h.p13.sub (h.p9.mul h.t4 (by decide))) (by decide))).add (ww.mul h.p12 (by decide))
    apply boundary m.pos _ q0
    apply u.transport
    · rfl
    ring
  exact interior (h.p14.neg.add (yy.mul h.p12 (by decide))) q1

#print axioms adjustedO
#print axioms adjustedE
#print axioms adjustedU
#print axioms adjustedV
#print axioms cost_final
#print axioms corrected
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Front

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Front
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 17000
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]

namespace Rate
variable {M A B F : Γ} (h : Rate M A B F)
include h

theorem E2 : M^6*F^5<A^3 := by
  rw [show M^6*F^5=(M*F)^3*(M^3*F^2) by simp only [pow_succ,pow_zero];ac_rfl]
  exact (mul_lt_of_lt_one_right (pow_pos (mul_pos h.pos h.fpos) _) h.small).trans_le
    (pow_le_pow_left₀ zero_le h.mid _)

theorem E3 : M^9*F^7<A^3 := (cost_final h).2

theorem E4 : M^12*F^9<A^3 := by
  rw [show M^12*F^9=(M*F)^3*(M^3*F^2)^3 by simp only [pow_succ,pow_zero];ac_rfl]
  exact (mul_lt_of_lt_one_right (pow_pos (mul_pos h.pos h.fpos) _)
    (pow_lt_one₀ zero_le h.small (by decide))).trans_le (pow_le_pow_left₀ zero_le h.mid _)

theorem E6 : M^18*F^13<A^3 := by
  have q := h.step h.even_minor
  rw [←pow_add] at q
  exact q

theorem O3 : M^9*(cost M B F*F^6)≤B^3 := (cost_final h).1

theorem O4 : M^12*(cost M B F*F^8)<B^3 := by
  rw [show M^12*(cost M B F*F^8)=M^9*(cost M B F*F^6)*(M^3*F^2)
    by simp only [pow_succ,pow_zero];ac_rfl]
  exact (mul_le_mul_of_nonneg_right h.O3 zero_le).trans_lt
    (mul_lt_of_lt_one_right (pow_pos h.bpos _) h.small)

theorem O6 : M^18*(cost M B F*F^12)<B^3 := by
  have q := h.step h.odd_minor
  rw [mul_assoc (cost _ _ _),←pow_add] at q
  exact q

theorem H6 : M^18*(cost M B F*F^13)<(A*B)^3 := by
  have q := h.step h.odd_next
  rw [mul_assoc (cost _ _ _),←pow_add] at q
  exact q

theorem G2 : M^6*F^3*A^3<1 := by
  rw [show M^6*F^3*A^3=M^6*(F^3*A^3) by ac_rfl]
  have s := mul_le_mul_of_nonneg_left h.first.le (zero_le : 0≤F^3)
  rw [←pow_succ] at s
  exact (mul_le_mul_of_nonneg_left s zero_le).trans_lt h.small_sq

theorem S5 : M^6*(cost M B F*F^3)*A^3≤B^3 := by
  rw [cost]
  rcases max_choice (1:Γ) (B^3/(M^6*F^4)) with e|e
  · rw [e,one_mul,show M^6*F^3*A^3=(M*(M*F)*A)^3 by simp only [pow_succ,pow_zero];ac_rfl]
    apply pow_le_pow_left₀ zero_le
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h.mid zero_le) zero_le).trans
      (by rw [←sq];exact h.last)
  rw [e]
  rw [show M^6*(B^3/(M^6*F^4)*F^3)*A^3=B^3*(A^3/F) by
    rw [div_mul_eq_mul_div,←mul_div_assoc,div_mul_eq_mul_div,←mul_div_assoc,
      div_eq_div_iff (mul_pos (pow_pos h.pos 6) (pow_pos h.fpos 4)).ne' h.fpos.ne']
    simp only [pow_succ,pow_zero]
    ac_rfl]
  exact mul_le_of_le_one_right zero_le ((div_le_one₀ h.fpos).mpr h.first.le)

theorem G5 : M^6*(cost M B F*F^2)*(A^2)^3<B^3 := by
  rw [show M^6*(cost M B F*F^2)*(A^2)^3=(M^6*(cost M B F*F^2)*A^3)*A^3
    by simp only [pow_succ,pow_zero];ac_rfl]
  have a := mul_lt_mul_of_pos_left h.first (mul_pos (mul_pos (pow_pos h.pos 6)
    (mul_pos h.cost_pos (pow_pos h.fpos 2))) (pow_pos h.apos 3))
  apply a.trans_le
  rw [mul_right_comm _ (A^3) F,mul_assoc (M^6),mul_assoc (cost _ _ _),←pow_succ]
  exact h.S5

theorem U5 : M^12*(cost M B F*F^7)*A^3<B^3 := by
  rw [mul_assoc,mul_assoc (cost _ _ _)]
  have s := mul_le_mul_of_nonneg_left h.first.le (zero_le : 0≤F^7)
  rw [←pow_succ] at s
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left s zero_le) zero_le).trans_lt h.O4

#print axioms E2
#print axioms E3
#print axioms E4
#print axioms E6
#print axioms O3
#print axioms O4
#print axioms O6
#print axioms H6
#print axioms G2
#print axioms S5
#print axioms G5
#print axioms U5
end Rate
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Front


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Final
noncomputable section
set_option maxHeartbeats 2350000
set_option maxRecDepth 23000
open Front
variable {K : Type} [Field K]

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
variable {v : Valuation K Γ} {F C A B : Γ} {x : Upper.Raw K} {Y T V W P L : ℕ→K} {Q O : ℕ→K}
variable {μ : K}
theorem at_width {n j : ℕ} {t : K} {D : Γ} (h : v t^3≤width F C n)
    (m : v μ^(3*j)*width F C n<D^3) : Upper.Decays v μ j D t := by
  unfold Upper.Decays
  by_contra! k
  have a := pow_le_pow_left₀ zero_le k 3
  rw [map_mul,map_pow,mul_pow,←pow_mul,mul_comm j] at a
  exact m.not_ge (a.trans (mul_le_mul_of_nonneg_left h zero_le))

theorem with_factor {n j : ℕ} {t a : K} {D H : Γ} (h : Trace v F C n t a)
    (m : v μ^(3*j)*width F C n*H^3<D^3) : v (μ^j*t)*H<D := by
  by_contra! k
  have b := pow_le_pow_left₀ zero_le k 3
  rw [mul_pow,map_mul,map_pow,mul_pow,←pow_mul,mul_comm j] at b
  exact m.not_ge (b.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h.bound zero_le) zero_le))

theorem edge_factor {n j : ℕ} {t a : K} {D H : Γ} (p : 0<v μ) (s : 0<H)
    (h : Trace v F C n t a) (m : v μ^(3*j)*width F C n*H^3≤D^3) :
    v (μ^j*(t-a))*H<D := by
  by_contra! k
  have b := pow_le_pow_left₀ zero_le k 3
  rw [mul_pow,map_mul,map_pow,mul_pow,←pow_mul,mul_comm j] at b
  exact (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h.error (pow_pos p _))
    (pow_pos s 3)).not_ge (m.trans b)

#print axioms at_width
#print axioms with_factor
#print axioms edge_factor

variable [chK : CharZero K]
include chK

structure Slice6 (v : Valuation K Γ) (μ : K) (A B : Γ) (x : Upper.Raw K) (T V W P L O : ℕ→K) : Prop where
  errO6 : v (μ^6*(termO6 V O))<A
  errT6 : v (μ^4*(termT6 T V W P))<A
  errD6 : v (μ^2*(termD6 V W L))<A
  errC6 : v (μ^3*(termC6 V P))<A
  errU6 : v (μ^4*(termU6 V P))<1
  errS6 : v (μ^2*(termS6 V L))<1
  errM6 : v (μ^1*(termM6 V))<1
  errG6 : v (μ^2*(termG6 V W L))*A<1

theorem slice6 (k : Tail T V P Q) (l : Relation Y T Q O)
    (m : Rate (v μ) A B F) (h : Inputs v F (cost (v μ) B F) x Y T V W P L) :
    Slice6 v μ A B x T V W P L O := by
  have s2 : v μ^6*F^4<1 := m.small_sq
  have s4 : v μ^12*F^8<1 := by
    rw [show v μ^12*F^8=(v μ^6*F^4)^2 by simp only [pow_succ,pow_zero];ac_rfl]
    exact pow_lt_one₀ zero_le s2 (by decide)
  constructor
  · exact at_width (μ:=μ) (j:=6) (D:=A) (viewO6 l h) m.E6
  · exact interior (μ:=μ) (j:=4) (D:=A) (viewT6 k l h) m.E4
  · exact interior (μ:=μ) (j:=2) (D:=A) (viewD6 h) m.E2
  · exact interior (μ:=μ) (j:=3) (D:=A) (viewC6 h) m.E3
  · exact interior (μ:=μ) (j:=4) (D:=1) (viewU6 h) (by rw [one_pow];exact s4)
  · exact interior (μ:=μ) (j:=2) (D:=1) (viewS6 h) (by rw [one_pow];exact s2)
  · exact interior (μ:=μ) (j:=1) (D:=1) (viewM6 h) (by rw [one_pow];exact m.small)
  · exact with_factor (μ:=μ) (j:=2) (D:=1) (H:=A) (viewG6 h) (by rw [one_pow];exact m.G2)

#print axioms Slice6
#print axioms slice6

structure Slice5 (v : Valuation K Γ) (μ : K) (A B : Γ) (x : Upper.Raw K) (T V W P L O : ℕ→K) : Prop where
  errO5 : v (μ^6*(termO5 V O))<B
  errT5 : v (μ^4*(termT5 T V W P))<B
  errC5 : v (μ^3*(termC5 V P-1/24*x.y 29*x.f^2))<B
  errU5 : v (μ^4*(termU5 V P))*A<B
  errV5 : v (μ^4*(termV5 P))<1
  errS5 : v (μ^2*(termS5 V P L-1/4*x.y 29*x.f))*A<B
  errR5 : v (μ^2*(termR5 L))<1
  errN5 : v (μ^1*(termN5 V))<1
  errZ5 : v (μ^2*(termZ5 V))*A<1
  errG5 : v (μ^2*(termG5 V W L))*A^2<B

theorem slice5 (k : Tail T V P Q) (l : Relation Y T Q O)
    (m : Rate (v μ) A B F) (h : Inputs v F (cost (v μ) B F) x Y T V W P L) :
    Slice5 v μ A B x T V W P L O := by
  have s2 : v μ^6*F^4<1 := m.small_sq
  have s4 : v μ^12*F^8<1 := by
    rw [show v μ^12*F^8=(v μ^6*F^4)^2 by simp only [pow_succ,pow_zero];ac_rfl]
    exact pow_lt_one₀ zero_le s2 (by decide)
  constructor
  · exact at_width (μ:=μ) (j:=6) (D:=B) (viewO5 l h) m.O6
  · exact interior (μ:=μ) (j:=4) (D:=B) (viewT5 k l h) m.O4
  · exact boundary m.pos (μ:=μ) (j:=3) (D:=B) (viewC5 h) m.O3
  · exact with_factor (μ:=μ) (j:=4) (D:=B) (H:=A) (viewU5 h) m.U5
  · exact interior (μ:=μ) (j:=4) (D:=1) (viewV5 h) (by rw [one_pow];exact s4)
  · exact edge_factor m.pos m.apos (μ:=μ) (j:=2) (D:=B) (H:=A) (viewS5 h) m.S5
  · exact interior (μ:=μ) (j:=2) (D:=1) (viewR5 h) (by rw [one_pow];exact s2)
  · exact interior (μ:=μ) (j:=1) (D:=1) (viewN5 h) (by rw [one_pow];exact m.small)
  · exact with_factor (μ:=μ) (j:=2) (D:=1) (H:=A) (viewZ5 h) (by rw [one_pow];exact m.G2)
  · exact with_factor (μ:=μ) (j:=2) (D:=B) (H:=A^2) (viewG5 h) m.G5

#print axioms Slice5
#print axioms slice5

structure Slice3 (v : Valuation K Γ) (μ : K) (A B : Γ) (x : Upper.Raw K) (T V W P L O : ℕ→K) : Prop where
  errO3 : v (μ^6*(termO3 V W O))<A*B
  errT3 : v (μ^4*(termT3 T V W P))<A*B
  errU3 : v (μ^4*(termU3 T V W P))<B
  errV3 : v (μ^4*(termV3 V W P))<A
  errR3 : v (μ^2*(termR3 V W L))<A
  errZ3 : v (μ^2*(termZ3 V W))<1

theorem slice3 (k : Tail T V P Q) (l : Relation Y T Q O)
    (m : Rate (v μ) A B F) (h : Inputs v F (cost (v μ) B F) x Y T V W P L) :
    Slice3 v μ A B x T V W P L O := by
  have s2 : v μ^6*F^4<1 := m.small_sq
  constructor
  · exact at_width (μ:=μ) (j:=6) (D:=A*B) (viewO3 l h) m.H6
  · have a := boundary (μ:=μ) (j:=4) (D:=A*B) m.pos (viewT3 k l h) m.principal
    unfold Upper.Decays at a
    rwa [sub_zero] at a
  · exact interior (μ:=μ) (j:=4) (D:=B) (viewU3 k l h) m.O4
  · exact interior (μ:=μ) (j:=4) (D:=A) (viewV3 k l h) m.E4
  · exact interior (μ:=μ) (j:=2) (D:=A) (viewR3 h) m.E2
  · exact interior (μ:=μ) (j:=2) (D:=1) (viewZ3 h) (by rw [one_pow];exact s2)

#print axioms Slice3
#print axioms slice3

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Final
