import SixthBranchOutput
import SixthBranchSpecialize
import SixthBranchInitial

/-! An entry is checked at its own precision. After specialization,
the extra two powers of Z arise exactly from the square-root letter. -/
namespace MF25.ReflectionSixthPacket.Source.Calc
open RatJet MultiplicationBudget MultiplicationBudget.BReflection.TransferBase64 Lift
open Lift.Poly Lift.Poly.Weighted
set_option maxHeartbeats 1800000
set_option maxRecDepth 32000

def extraPower (i : Fin 11) : ℕ := if i.val=5 ∨ i.val=8 then 0 else 2

def tick (d : ℕ) := Expr.lit [(d,1)]
def lead (i : Fin 11) (d : ℕ) (p : RP) :=
  (if i.val=5 ∨ i.val=8 then num 1 else root)*tick d*Expr.lit (rooted p)

def wins (a : Plan) (i : Fin 11) (d : ℕ) (p : RP) : Bool :=
  tableOK p && Nat.blt d 64 && Nat.ble (d+extraPower i) a.n &&
    Expr.agrees (d+extraPower i) (a.output i) (lead i d p)

variable {A : Type} [CommRing A] [Algebra ℚ A]

theorem tick_read (x : ℕ → A) {d : ℕ} (h : d<64) : (tick d).read x=x 0^d := by
  change evalR 43 x [(d,1)]=_
  rw [evalR,evalR,map_one,one_mul,add_zero,evalMKey,Nat.mod_eq_of_lt h,
    Nat.div_eq_of_lt h,evalMKey_zero,mul_one]

theorem lead_read (x y : ℕ → A) (e : ∀ j<17, y j=square x 5 (j+1)) (i : Fin 11)
    {d : ℕ} (hd : d<64) {p : RP} (hp : tableOK p=true) :
    (lead i d p).read x=(if i.val=5 ∨ i.val=8 then 1 else x 0^2*x 5)*x 0^d*evalR 42 y p := by
  rw [lead,Expr.read_mul,Expr.read_mul,tick_read _ hd,Plan.read_if,num_read,map_one (algebraMap ℚ A),root_read]
  rw [show (Expr.lit (rooted p)).read x=evalR 42 y p from value_rooted x y e p hp]

variable [Nontrivial A] {K : Type} [Field K]
theorem wins_read {a : Plan} (h : a.Sound) {i : Fin 11} {d : ℕ} {p : RP}
    (q : wins a i d p=true) (γ : K →+* A) (μ : NormalB.Labels K) (hm : μ 29=1) (z ω : A)
    (u : Column A) (hw : ω^2=u 4) (hz : z^(d+extraPower i+1)=0) :
    generic (γ ∘ μ) (chart a.b (γ ∘ μ) z u) z (z^2*ω) i=
      (if i.val=5 ∨ i.val=8 then 1 else z^2*ω)*z^d*evalR 42 (pack (γ ∘ Labels.six μ) u) p := by
  simp only [wins,Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq] at q
  let x := word (γ ∘ μ) z ω u
  have tx : x 0^(a.n+1)=0 := pow_eq_zero_of_le (Nat.add_le_add_right q.1.2 1) hz
  have he : x 0^(d+extraPower i+1)=0 := hz
  have eq := Expr.eq_of_agrees x he q.2
  rw [Plan.read_output x tx h,lead_read _ _ (early γ μ z ω u hw) _ q.1.1.2 q.1.1.1] at eq
  have gm : (γ ∘ μ) 29=1 := by rw [Function.comp_apply,hm,map_one]
  unfold x at eq
  rw [at_actual _ _ gm z ω u hw] at eq
  exact eq

#print axioms tick_read
#print axioms lead_read
#print axioms wins_read
end MF25.ReflectionSixthPacket.Source.Calc
