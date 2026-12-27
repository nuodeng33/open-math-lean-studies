import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import SixthPacketGeneric
import Mathlib.Tactic.FinCases

namespace MF25.ReflectionSixthPacket

variable {K : Type*} [Field K] [CharZero K]

def P (e w L : K) := (5920*e^2 + 480*e*w + 9*w^2)/360 + L*w
def Q (e w L : K) := (9200*e^2 + 1120*e*w + 33*w^2)/600 - L*w

theorem first_sum (e w L : K) :
    P e w L + Q e w L = 16/1800*(55*e + 3*w)*(65*e + 3*w) := by
  unfold P Q
  ring

theorem first_split {e w L : K} (hp : P e w L = 0) (hq : Q e w L = 0) (hw : w ≠ 0) :
    e ≠ 0 ∧ L ≠ 0 ∧ (55*e + 3*w = 0 ∨ 65*e + 3*w = 0) := by
  have hs := first_sum e w L
  rw [hp, hq, add_zero, mul_assoc] at hs
  have hd := mul_eq_zero.mp ((mul_eq_zero.mp hs.symm).resolve_left (by norm_num))
  have he : e ≠ 0 := by
    intro hz
    have h3 : 3*w = 0 := by simpa [hz] using hd
    exact mul_ne_zero (by norm_num) hw h3
  refine ⟨he, ?_, hd⟩
  intro hz
  subst L
  unfold P at hp
  apply pow_ne_zero 2 he
  rcases hd with h | h
  · linear_combination (360*hp - (3*w + 105*e)*h)/145
  · linear_combination ((3*w + 95*e)*h - 360*hp)/255

def a (e V : K) := 2*e/3 - 7*V/5
def P' (a e w L : K) := 40*a^2 - 4*e^2/3 + L*w
def Q' (a e w L : K) := 88*a^2 - 128*a*e/3 + 14*e^2/3 - L*w

theorem second_sum (a e w L : K) :
    P' a e w L + Q' a e w L = 2/3*(8*a - e)*(24*a - 5*e) := by
  unfold P' Q'
  ring

theorem second_split {e w L V : K}
    (hp : P' (a e V) e w L = 0) (hq : Q' (a e V) e w L = 0) (hv : V ≠ 0) :
    e ≠ 0 ∧ w ≠ 0 := by
  have hs := second_sum (a e V) e w L
  rw [hp, hq, add_zero, mul_assoc] at hs
  have hd := mul_eq_zero.mp ((mul_eq_zero.mp hs.symm).resolve_left (by norm_num))
  have he : e ≠ 0 := by
    intro hz
    apply hv
    unfold a at hd
    rcases hd with h | h
    · linear_combination (65*hz - 15*h)/168
    · linear_combination (55*hz - 5*h)/168
  refine ⟨he, ?_⟩
  intro hz
  subst w
  unfold P' at hp
  apply pow_ne_zero 2 he
  rcases hd with h | h
  · linear_combination (15*(8*a e V + e)*h - 24*hp)/17
  · linear_combination (72*hp - 5*(24*a e V + 5*e)*h)/29

theorem packet_count : (2*3 + 2*15)/3 = (12 : ℕ) := by norm_num

theorem packet_even : Even (12 : ℕ) := by
  refine ⟨6, ?_⟩
  norm_num

#print axioms first_sum
#print axioms first_split
#print axioms second_sum
#print axioms second_split
#print axioms packet_count
#print axioms packet_even

end MF25.ReflectionSixthPacket

namespace MF25.ReflectionSixthPacket
variable {K : Type*} [Field K] [CharZero K]
set_option maxHeartbeats 800000
set_option maxRecDepth 16000

def firstJac (e w L : K) :=
  ((11840*e+480*w)/360)*((1120*e+66*w)/600-L) -
  ((480*e+18*w)/360+L)*((18400*e+1120*w)/600)

def secondJac (e V L : K) :=
  -L*((80*a e V*2/3-8*e/3)+(176*a e V*2/3-128*(a e V+2*e/3)/3+28*e/3))

theorem first_increment (e w L x y : K) :
    P (e+x) (w+y) L - P e w L - P x y 0 =
      (11840*e+480*w)/360*x + ((480*e+18*w)/360+L)*y ∧
    Q (e+x) (w+y) L - Q e w L - Q x y 0 =
      (18400*e+1120*w)/600*x + ((1120*e+66*w)/600-L)*y := by
  unfold P Q
  constructor <;> ring

theorem second_increment (e w L V x y : K) :
    P' (a (e+x) V) (e+x) (w+y) L - P' (a e V) e w L - P' (a x 0) x y 0 =
      (80*a e V*2/3-8*e/3)*x + L*y ∧
    Q' (a (e+x) V) (e+x) (w+y) L - Q' (a e V) e w L - Q' (a x 0) x y 0 =
      (176*a e V*2/3-128*(a e V+2*e/3)/3+28*e/3)*x - L*y := by
  unfold P' Q' a
  constructor <;> ring

theorem first_complete {e w L : K} (hL : L ≠ 0) :
    (P e w L = 0 ∧ Q e w L = 0 ∧ w ≠ 0) ↔
      (e=1320*L/29 ∧ w= -24200*L/29) ∨ (e= -520*L/17 ∧ w=33800*L/51) := by
  constructor
  · rintro ⟨hp,hq,hw⟩
    obtain ⟨_,_,h|h⟩ := first_split hp hq hw
    · left
      have he : e = -(3*w)/55 := by linear_combination h/55
      unfold P at hp
      rw [he] at hp
      have hprod : w*(29*w+24200*L)=0 := by linear_combination 24200*hp
      have h1 := (mul_eq_zero.mp hprod).resolve_left hw
      exact ⟨by linear_combination h/55-3*h1/1595,by linear_combination h1/29⟩
    · right
      have he : e = -(3*w)/65 := by linear_combination h/65
      unfold P at hp
      rw [he] at hp
      have hprod : w*(51*w-33800*L)=0 := by linear_combination -33800*hp
      have h1 := (mul_eq_zero.mp hprod).resolve_left hw
      exact ⟨by linear_combination h/65-3*h1/3315,by linear_combination h1/51⟩
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> unfold P Q <;>
      exact ⟨by ring,by ring,div_ne_zero (mul_ne_zero (by norm_num) hL) (by norm_num)⟩

theorem first_simple {e w L : K} (hp : P e w L=0) (hq : Q e w L=0) (hw : w ≠ 0) :
    firstJac e w L ≠ 0 := by
  have hL := (first_split hp hq hw).2.1
  rcases (first_complete hL).mp ⟨hp,hq,hw⟩ with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [show firstJac (1320*L/29) (-24200*L/29) L = 19360*L^2/87 by unfold firstJac;ring]
    exact div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hL)) (by norm_num)
  · rw [show firstJac (-520*L/17) (33800*L/51) L = 27040*L^2/153 by unfold firstJac;ring]
    exact div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hL)) (by norm_num)

theorem second_complete {e w L V : K} (hL : L ≠ 0) :
    (P' (a e V) e w L=0 ∧ Q' (a e V) e w L=0) ↔
      (e=168*V/65 ∧ w=19992*V^2/(4225*L)) ∨
      (e=168*V/55 ∧ w= -11368*V^2/(3025*L)) := by
  constructor
  · rintro ⟨hp,hq⟩
    have hs := second_sum (a e V) e w L
    rw [hp,hq,add_zero,mul_assoc] at hs
    rcases mul_eq_zero.mp ((mul_eq_zero.mp hs.symm).resolve_left (by norm_num)) with h|h
    · unfold a at h
      have he : e=168*V/65 := by linear_combination 3*h/13
      refine Or.inl ⟨he,(eq_div_iff (mul_ne_zero (by norm_num) hL)).mpr ?_⟩
      unfold P' a at hp
      rw [he] at hp
      linear_combination 4225*hp
    · unfold a at h
      have he : e=168*V/55 := by linear_combination h/11
      refine Or.inr ⟨he,(eq_div_iff (mul_ne_zero (by norm_num) hL)).mpr ?_⟩
      unfold P' a at hp
      rw [he] at hp
      linear_combination 3025*hp
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> unfold P' Q' a <;> constructor <;> field_simp <;> ring

theorem second_simple {e w L V : K} (hp : P' (a e V) e w L=0) (hq : Q' (a e V) e w L=0)
    (hL : L ≠ 0) (hv : V ≠ 0) : secondJac e V L ≠ 0 := by
  rcases (second_complete hL).mp ⟨hp,hq⟩ with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [show secondJac (168*V/65) V L = 224*V*L/15 by unfold secondJac a;ring]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hv) hL) (by norm_num)
  · rw [show secondJac (168*V/55) V L = -224*V*L/15 by unfold secondJac a;ring]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hv) hL) (by norm_num)

#print axioms first_increment
#print axioms second_increment
#print axioms first_complete
#print axioms second_complete
#print axioms first_simple
#print axioms second_simple
end MF25.ReflectionSixthPacket

/-! The row operations preserve the entire solution functor. In particular
the result holds in dual numbers. The two remaining parameters are e and w.
The other high and low labels are arbitrary fixed elements. -/
namespace MF25.ReflectionSixthPacket.RatJet.Sixth.Solution
open MultiplicationBudget.BReflection.TransferBase64
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 22000

def free (j : ℕ) := j==5 || decide (10≤j)

def supportsKey : ℕ → ℕ → ℕ → Bool
  | 0,_,_ => true
  | n+1,i,k => (free i || k%64==0) && supportsKey n (i+1) (k/64)

def supports (p : RP) := p.all fun t => supportsKey 42 0 t.1

variable {A : Type} [CommRing A] [Algebra ℚ A] {x y : ℕ → A}

def Agrees (x y : ℕ → A) := ∀ i, free i=true → x i=y i

omit [Algebra ℚ A] in
theorem mono_congr (he : Agrees x y) : ∀ n i k, supportsKey n i k=true →
    evalMKey x n i k=evalMKey y n i k
  | 0,_,_,_ => rfl
  | n+1,i,k,h => by
    simp only [supportsKey,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at h
    rw [evalMKey,evalMKey,mono_congr he n _ _ h.2]
    rcases h.1 with hi|hi
    · rw [he i hi]
    · rw [hi,pow_zero,pow_zero]

theorem polynomial_congr (he : Agrees x y) : ∀ p : RP, supports p=true →
    evalR 42 x p=evalR 42 y p
  | [],_ => rfl
  | (k,c)::ps,h => by
    simp only [supports,List.all_cons,Bool.and_eq_true] at h
    rw [evalR,evalR,mono_congr he _ _ _ h.1,polynomial_congr he ps h.2]

structure Data where
  row : Fin 11 → RP
  value : Fin 10 → RP
  p : RP
  q : RP
  hp : supports p=true
  hq : supports q=true
  hv : ∀ j, supports (value j)=true

namespace Data
variable (D : Data)
def reduced (x : ℕ → A) := evalR 42 x D.p=0 ∧ evalR 42 x D.q=0
def solved (x : ℕ → A) := ∀ j : Fin 10, j.val≠5 → x j.val=evalR 42 x (D.value j)
def rows (x : ℕ → A) := ∀ i, evalR 42 x (D.row i)=0
def valid (A : Type) [CommRing A] [Algebra ℚ A] :=
  ∀ x : ℕ → A, D.rows x ↔ D.solved x ∧ D.reduced x

def setPair (b : ℕ → A) (p : A × A) (j : ℕ) :=
  if j=5 then p.1 else if j=13 then p.2 else b j

def fill (x : ℕ → A) (j : ℕ) :=
  if h : j<10 ∧ j≠5 then evalR 42 x (D.value ⟨j,h.1⟩) else x j

def fixed (b x : ℕ → A) := ∀ j, 10≤j → j≠13 → x j=b j

abbrev Solutions (b : ℕ → A) := {x : ℕ → A // fixed b x ∧ D.rows x}
abbrev Pairs (b : ℕ → A) := {p : A × A // D.reduced (setPair b p)}

theorem reduced_congr (h : Agrees x y) : D.reduced x ↔ D.reduced y := by
  rw [reduced,reduced,polynomial_congr h _ D.hp,polynomial_congr h _ D.hq]

theorem fill_agrees (x : ℕ → A) : Agrees (D.fill x) x := by
  intro i h
  simp only [free,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  have hn : ¬(i<10 ∧ i≠5) := by omega
  exact dite_eq_right hn

theorem fill_solved (x : ℕ → A) : D.solved (D.fill x) := by
  intro j hj
  rw [polynomial_congr (D.fill_agrees x) _ (D.hv j)]
  exact dite_eq_left ⟨j.isLt,hj⟩

omit [CommRing A] [Algebra ℚ A] in
theorem restore {b x : ℕ → A} (h : fixed b x) : Agrees x (setPair b (x 5,x 13)) := by
  intro j hj
  simp only [free,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at hj
  unfold setPair
  split
  · subst j; rfl
  · split
    · subst j; rfl
    · exact h j (by omega) (by assumption)

def project (b : ℕ → A) (h : D.valid A) : D.Solutions b → D.Pairs b := fun x =>
  ⟨(x.val 5,x.val 13),(D.reduced_congr (restore x.property.1)).mp ((h _).mp x.property.2).2⟩

def insert (b : ℕ → A) (h : D.valid A) : D.Pairs b → D.Solutions b := fun p => by
  let z := setPair b p.val
  refine ⟨D.fill z,?_,(h _).mpr ⟨D.fill_solved z,(D.reduced_congr (D.fill_agrees z)).mpr p.property⟩⟩
  intro j hj he
  rw [D.fill_agrees z j (by simp [free,hj])]
  have hn : j≠5 := by omega
  simp only [z,setPair,ite_eq_right he,ite_eq_right hn]

def eliminate (b : ℕ → A) (h : D.valid A) : D.Solutions b ≃ D.Pairs b where
  toFun := D.project b h
  invFun := D.insert b h
  left_inv := by
    intro x
    apply Subtype.ext
    funext j
    let z := setPair b (x.val 5,x.val 13)
    have he : Agrees x.val z := restore x.property.1
    change D.fill z j=x.val j
    by_cases hj : j<10 ∧ j≠5
    · let k : Fin 10 := ⟨j,hj.1⟩
      rw [fill,dite_eq_left hj]
      exact (polynomial_congr he _ (D.hv k)).symm.trans
        (((h _).mp x.property.2).1 k hj.2).symm
    · have hf : free j=true := by
        simp only [free,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq]
        omega
      exact (D.fill_agrees z j hf).trans (he j hf).symm
  right_inv := by
    intro p
    apply Subtype.ext
    let z := setPair b p.val
    change (D.fill z 5,D.fill z 13)=p.val
    rw [D.fill_agrees z 5 (by decide),D.fill_agrees z 13 (by decide)]
    rfl

#print axioms polynomial_congr
#print axioms eliminate
end Data
end
end MF25.ReflectionSixthPacket.RatJet.Sixth.Solution
