import FirstPeakFifthLowRead

/-! The scaled physical equations read at any nilpotent element of order seven. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Fifth.Calc
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet Tail
noncomputable section
set_option maxHeartbeats 30000000
set_option maxRecDepth 64000
variable {R : Type} [CommRing R]
def u10 (d : Division R) (z : R) :=
  let T := d.T
  let V := d.V
  let W := d.W
  let P := pOf d.Y d.T
  let O := d.Y%ₘd.T
  z*O.coeff 10-d.s*(P.coeff 8-T.coeff 9*d.P)+d.r*W.coeff 2*d.P+
    (V.coeff 6*P.coeff 8-P.coeff 6+d.P*(T.coeff 7-W.coeff 1*V.coeff 6-T.coeff 10*V.coeff 5))
def u9 (d : Division R) (z : R) :=
  let T := d.T
  let V := d.V
  let W := d.W
  let P := pOf d.Y d.T
  let O := d.Y%ₘd.T
  z*O.coeff 9-d.s*(P.coeff 7-d.P*T.coeff 8)-d.r*P.coeff 8+
    (V.coeff 5*P.coeff 8-P.coeff 5-W.coeff 2*P.coeff 7+
      d.P*(T.coeff 6-W.coeff 0*V.coeff 6-T.coeff 9*V.coeff 5))+d.r*d.P*T.coeff 9
def u11 (d : Division R) (z : R) :=
  z*(d.Y%ₘd.T).coeff 11-((pOf d.Y d.T).coeff 7-d.P*d.V.coeff 4)+d.s*d.P*d.W.coeff 2
def u7 (d : Division R) (z : R) :=
  z*(d.Y%ₘd.T).coeff 7-(Wide.lin d.T d.V d.W (pOf d.Y d.T) 1 d.s d.r).coeff 7-
    d.V.coeff 5*u10 d z-d.V.coeff 6*u9 d z-(d.V.coeff 4-d.V.coeff 6*d.V.coeff 6)*u11 d z
def first (d : Division R) (j : ℕ) := (shiftR0 (d.Y/ₘd.T) d.V).coeff j
def middle (d : Division R) (j : ℕ) := (shiftR1 (d.Y/ₘd.T) d.V (wbar d.V d.W)).coeff j
def last (d : Division R) (j : ℕ) := (shiftR2 (d.Y/ₘd.T) d.V (wbar d.V d.W)).coeff j
def sixAt (d : Division R) (f : ℕ → R) := f 6-d.F*f 5
def threeAt (d : Division R) (f : ℕ → R) := f 3-d.k*f 5-d.l*f 6
def observations (d : Division R) (z q : R) : Fin 15 → R :=
  ![u10 d z,(d.Y%ₘd.T).coeff 11,Thin.UnitPhase.beta d z q 5,Thin.UnitPhase.beta d z q 6,
     u7 d z,Thin.UnitPhase.mix d z q,d.N,sixAt d (first d),threeAt d (first d),
     sixAt d (middle d),threeAt d (middle d),last d 5,sixAt d (last d),middle d 5,first d 5]

variable [Algebra ℚ R] (v : ℕ → R) [Nontrivial R] (hv : v 0^(6+1)=0)
include hv

theorem read_level (i : ℕ) (hi : 3≤ i) :
    (level i).read v=Tenth.Rescaled.level (point v) (z.read v) i := by
  rw [level,Expr.read_sub,Expr.read_mul,read_lower v hv i hi,read_lower v hv 8 (by decide),
    slot_read,colV v hv]
  rfl

theorem read_nine : nine.read v=Tenth.Rescaled.nine (point v) (z.read v) := by
  rw [nine,Expr.read_sub,Expr.read_mul,read_level v hv 9 (by decide),read_level v hv 11 (by decide),
    slot_read,colV v hv]
  rfl

theorem read_beta (i : ℕ) (hi : 3≤ i) :
    (beta i).read v=Thin.UnitPhase.beta (point v) (z.read v) (q.read v) i := by
  simp only [beta,Expr.read_sub,Expr.read_add,Expr.read_mul,read_level v hv i hi,
    read_level v hv 10 (by decide),read_nine v hv,slot_read,colV v hv,colP v hv]
  rfl

theorem read_mix :
    mix.read v=Thin.UnitPhase.mix (point v) (z.read v) (q.read v) := by
  simp only [mix,Expr.read_sub,Expr.read_mul,read_beta v hv 3 (by decide),
    read_beta v hv 5 (by decide),read_beta v hv 6 (by decide),slot_read,colW v hv]
  rfl

theorem read_top :
    e10.read v=u10 (point v) (z.read v) ∧ rem7.read v=u7 (point v) (z.read v) := by
  simp only [rem7,e10,e9,e11,Expr.read_sub,Expr.read_mul,Expr.read_add,read_linear v hv 7 (by decide),
    colO v hv,colP v hv,slot_read,colT v hv,colV v hv,colW v hv]
  exact ⟨rfl,rfl⟩

theorem program_eq (i : Fin 15) : (program.getD i.val nul).read v=
    observations (point v) (z.read v) (q.read v) i := by
  fin_cases i
  · exact (read_top v hv).1
  · exact colO v hv 11
  · exact read_beta v hv 5 (by decide)
  · exact read_beta v hv 6 (by decide)
  · exact (read_top v hv).2
  · exact read_mix v hv
  · change N.read v=(point v).N
    rw [N,Expr.read_sub,Expr.read_mul,colP v hv,slot_read,colV v hv]
    rfl
  · change (six F0).read v=_
    rw [six,Expr.read_sub,Expr.read_mul,col0 v hv,col0 v hv]
    rfl
  · change (three F0).read v=_
    simp only [three,Expr.read_sub,Expr.read_mul,col0 v hv,slot_read,colW v hv]
    rfl
  · change (six F1).read v=_
    rw [six,Expr.read_sub,Expr.read_mul,col1 v hv,col1 v hv]
    rfl
  · change (three F1).read v=_
    simp only [three,Expr.read_sub,Expr.read_mul,col1 v hv,slot_read,colW v hv]
    rfl
  · exact col2 v hv 5
  · change (six F2).read v=_
    rw [six,Expr.read_sub,Expr.read_mul,col2 v hv,col2 v hv]
    rfl
  · exact col1 v hv 5
  exact col0 v hv 5

theorem factored (i : Fin 15) :
    observations (point v) (z.read v) (q.read v) i=(rhs i.val).read v :=
  (program_eq v hv i).symm.trans (Expr.eq_of_agrees v hv (valid_all i))

#print axioms read_beta
#print axioms read_top
#print axioms program_eq
#print axioms factored
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Fifth.Calc
