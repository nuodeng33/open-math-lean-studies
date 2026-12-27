import FirstPeakOcticJetSolution
import FirstPeakOcticForceEstimate

/-! Invert the recentering and the two independent amplitudes. The lowest 23 target coordinates stay in the argument of the ordered equations. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 15500000
set_option maxRecDepth 62000

variable {K : Type} [Field K] [CharZero K] (y : K[X]) (w : RowInput K) (d o : K)

def bare : ℕ → K
  | 0 => 0
  | 1 => Force.evenHead y w
  | 2 => Force.oddHead y w
  | 3 => w.f
  | 4 => w.g
  | 5 => w.x
  | 6 => w.t
  | 7 => w.u
  | 8 => w.c
  | 9 => w.s
  | 10 => w.r
  | 11 => y.coeff 30
  | 12 => y.coeff 29
  | 13 => Force.signal y
  | 14 => y.coeff 28
  | 15 => y.coeff 25
  | 16 => y.coeff 26
  | 17 => y.coeff 23
  | 18 => y.coeff 24
  | _ => 0

def packed : ℕ → K
  | 0 => d
  | 1 => Force.evenHead y w/d
  | 2 => Force.oddHead y w/o
  | 3 => w.f/d
  | 4 => w.g/o
  | 5 => w.x
  | 6 => w.t
  | 7 => w.u
  | 8 => w.c
  | 9 => w.s/d
  | 10 => w.r/o
  | 11 => y.coeff 30/d
  | 12 => y.coeff 29/o
  | 13 => Force.signal y/(o*d)
  | 14 => y.coeff 28/d^2
  | 15 => y.coeff 25/(o*d^2)
  | 16 => y.coeff 26/d^3
  | 17 => y.coeff 23/(o*d^3)
  | 18 => y.coeff 24/d^4
  | 19 => o/d
  | i+20 => if i<23 then y.coeff i/Force.denominator d o i else 0

theorem mark_read (x : ℕ → K) {i j : ℕ} (hi : i<42) (hj : j<64) :
    (mark i j).read x=x 0^j*x (i+1) := value_atom x hi hj

theorem unpack (dn : d≠0) (on' : o≠0) :
    inputAt (packed y w d o)=bare y w := by
  funext i
  by_cases l : i≤18
  · interval_cases i <;>
      simp (disch := decide) only [inputAt,letter,Expr.read_mul,factor_value,mark_read,
        packed,bare,pow_zero,pow_one,one_mul,read_zero]
    all_goals field_simp
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 19≤ i by omega)
  rw [add_comm]
  rfl

theorem unpack_data (dn : d≠0) (on' : o≠0) (hd : w.d=1) :
    data (packed y w d o)=w := by
  have h (i : ℕ) : (letter i).read (packed y w d o)=bare y w i :=
    congrFun (unpack y w d o dn on') i
  simp only [data,Ast,Bst,Gst,Xst,Tst,Ust,Cst,Sst,Rst,Expr.read_add,Expr.read_mul,
    h,num_read,←hd,bare]
  have a : Force.evenHead y w+algebraMap ℚ K (3/8)*y.coeff 30=w.a := by
    norm_num [Force.evenHead];ring
  have b : Force.oddHead y w+algebraMap ℚ K (3/8)*y.coeff 29=w.b := by
    norm_num [Force.oddHead];ring
  rw [a,b]

theorem unpack_low (dn : d≠0) (on' : o≠0) (i : ℕ) (hi : i<23) :
    (Yst i).read (packed y w d o)=y.coeff i := by
  have k : packed y w d o (19+i+1)=y.coeff i/Force.denominator d o i := by
    rw [show 19+i+1=i+20 by omega,packed,ite_eq_left hi]
  rw [Yst,ite_eq_left hi]
  unfold low
  split
  next e =>
    rw [mark_read _ (by omega) (by omega),k]
    change d^((32-i)/2)*(y.coeff i/Force.denominator d o i)=_
    rw [Force.denominator,ite_eq_left e,one_mul,mul_div_cancel₀ _ (pow_ne_zero _ dn)]
  next e =>
    rw [Expr.read_mul,factor_value,mark_read _ (by omega) (by omega),k]
    change o/d*(d^((32-i)/2)*(y.coeff i/Force.denominator d o i))=_
    rw [←mul_assoc,Force.denominator,ite_eq_right e]
    exact mul_div_cancel₀ _ (mul_ne_zero (div_ne_zero on' dn) (pow_ne_zero _ dn))
  all_goals omega

theorem unpack_labels (dn : d≠0) (on' : o≠0) (hy : Centered y 32) :
    NormalB.target (labels (packed y w d o))=y := by
  refine Eq.trans ?_ (NormalB.centered_series hy)
  apply congrArg NormalB.target
  funext i
  change (Yst i.val).read (packed y w d o)=_
  by_cases lo : i.val<23
  · exact unpack_low y w d o dn on' i.val lo
  have h (j : ℕ) : (letter j).read (packed y w d o)=bare y w j :=
    congrFun (unpack y w d o dn on') j
  have e : i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨
      i.val=28 ∨ i.val=29 ∨ i.val=30 := by omega
  change _=y.coeff i.val
  rcases e with e|e|e|e|e|e|e|e <;> rw [e] <;>
    norm_num [Yst,Expr.read_add,Expr.read_mul,num_read,h,bare,Force.signal]
  ring

#print axioms mark_read
#print axioms unpack
#print axioms unpack_data
#print axioms unpack_low
#print axioms unpack_labels
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
