import FirstPeakOcticMidSection
import FirstPeakOcticMidCert
import FirstPeakOcticJetReciprocalTop
import FirstPeakOcticPairedIntegral

/-! Read all original coordinates into the exact two-stage projection. The low inputs are used at their original values. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Mid
noncomputable section
set_option maxHeartbeats 16500000
set_option maxRecDepth 62000

open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
open Jet.InverseX (η)
open Semilinear StagesB MF25.BGenericSquare

variable {K : Type} [Field K] [CharZero K] {y : K[X]} {w : RowInput K}

def raw (y : K[X]) (w : RowInput K) : ℕ → K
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
  | 19 => y.coeff 22
  | 20 => y.coeff 21
  | 42 => η y w
  | j => if j≤41 then y.coeff (j-21) else 0

omit [CharZero K] in
theorem zero : (raw y w 0)^(0+1)=0 := by rw [pow_one];rfl

theorem link : HighInput (raw y w) := by
  unfold HighInput Xst lead
  simp only [Expr.read_mul,Expr.read_add,num_read,map_ofNat,
    letter_read _ 42 (by decide) (by decide),letter_read _ 5 (by decide) (by decide),
    letter_read _ 1 (by decide) (by decide),letter_read _ 2 (by decide) (by decide),
    letter_read _ 13 (by decide) (by decide)]
  rfl

theorem frame_eq (y : K[X]) (h : w.d=1) : data (raw y w)=w := by
  simp only [data,Ast,Bst,Gst,Xst,Tst,Ust,Cst,Sst,Rst,Expr.read_add,Expr.read_mul,num_read,
    letter_read _ 1 (by decide) (by decide),letter_read _ 2 (by decide) (by decide),
    letter_read _ 3 (by decide) (by decide),letter_read _ 4 (by decide) (by decide),
    letter_read _ 5 (by decide) (by decide),letter_read _ 6 (by decide) (by decide),
    letter_read _ 7 (by decide) (by decide),letter_read _ 8 (by decide) (by decide),
    letter_read _ 9 (by decide) (by decide),letter_read _ 10 (by decide) (by decide),
    letter_read _ 11 (by decide) (by decide),letter_read _ 12 (by decide) (by decide)]
  norm_num [raw,Force.evenHead,Force.oddHead]
  rw [←h]
  congr 1 <;> ring

theorem slot_eq (y : K[X]) (w : RowInput K) (i : Fin 31) :
    (Yst i.val).read (raw y w)=y.coeff i.val := by
  fin_cases i <;> norm_num [Yst,letter_read,num_read,raw,Force.signal]
  ring

theorem target_eq (w : RowInput K) (hy : Centered y 32) : poly (raw y w) Y=y := by
  calc
    _=NormalB.target (OrderedB.values y) := by
      rw [←NormalB.centered_series (centered (raw y w) (by decide) topY)]
      apply congrArg NormalB.target
      funext i
      change (poly (raw y w) Y).coeff i.val=y.coeff i.val
      rw [←slot_read,Expr.eq_of_agrees (raw y w) zero (List.all_eq_true.mp yslots i.val
        (List.mem_range.mpr (by omega))),slot_eq]
    _=y := NormalB.centered_series hy

theorem original_data [Algebra PencilField K] {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} (m : Model v y w) (hc : CenteredAtZero v) (h : w.d=1) :
    SourceData v (raw y w) := by
  refine ⟨?_,zero,link,?_⟩
  · intro t
    have z := hc.bound (C (algebraMap ℚ (MF25.BGenericSquare.L 31) t))
    have q : baseMap K (C (algebraMap ℚ (MF25.BGenericSquare.L 31) t))=algebraMap ℚ K t :=
      DFunLike.congr_fun (Subsingleton.elim ((baseMap K).comp (C.comp (algebraMap ℚ (MF25.BGenericSquare.L 31))))
        (algebraMap ℚ K)) t
    rwa [q] at z
  have e : rows (poly (raw y w) Y) (data (raw y w))=0 := by
    rw [target_eq _ m.center,frame_eq _ h]
    exact m.solve
  intro i
  let z := raw y w
  have a : (eqn i.val).read z=Jet.adjusted ((letter 11).read z) ((letter 12).read z)
      (rows (poly z Y) (data z)) i.val := by
    have hz : z 0^(0+1)=0 := zero
    have hi : HighInput z := link
    fin_cases i <;> simp only [eqn,line,Jet.adjusted,Expr.read_sub,Expr.read_mul,
      Expr.read_add,J_eq z hz hi,R_eq z hz hi,num_read] <;> rfl
  exact a.trans (Jet.adjust_zero _ _ _ (fun j => congrFun e j) i)

#print axioms link
#print axioms frame_eq
#print axioms slot_eq
#print axioms target_eq
#print axioms original_data
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Mid

/-! A chart with two small parameters. The normalized point uses the t and c fields for the two projective ratios and v for the mixed cubic coordinate. The refined chart uses L for the leading part of the largest ratio. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Mid
noncomputable section
set_option maxHeartbeats 16500000
set_option maxRecDepth 62000

open Residual.Paired

variable {K : Type} [Field K]

structure Gauge (K : Type) where
  m : K
  p : K
  q : K
  a : K
  b : K

structure Gauge.Valid (d : Gauge K) (x : ℕ → K) : Prop where
  hm : d.m≠0
  hp : d.p≠0
  hq : d.q≠0
  ha : d.a≠0
  hb : d.b≠0
  t : x 6=1/(d.p*d.q*d.m^2)
  c : x 8=1/(d.p^2*d.q*d.m^3)

def forceQ (x : ℕ → K) := x 16-7*x 11*x 14/8+35*x 11^3/128

def point (d : Gauge K) (x : ℕ → K) : Point K where
  x := d.m*x 5
  t := d.p
  c := d.q
  v := d.m*x 42/(d.a*d.b)
  u := d.m^2*x 7
  a := x 1/d.a
  f := d.m*x 3/d.a
  s := d.q*d.m^2*x 9/d.a
  b := x 2/d.b
  g := d.m*x 4/d.b
  r := d.q*d.m^2*x 10/d.b
  n := x 13/(d.a*d.b)
  P := d.m*d.b^2/d.a
  Q := d.m*forceQ x/d.a
  L := d.m*d.a^2*(-x 12/8)/d.b
  Z := d.m*(-x 11^3/512)/d.a

def bend (w : Point K) (m δ : K) : Point K :=
  {w with x:=w.x/δ, v:=w.v/δ, u:=w.u/δ, a:=w.a/δ, b:=w.b/δ, f:=w.f/δ,s:=w.s/δ,P:=w.P/δ^2,L:=m/δ,Z:=0}

def mass (d : Gauge K) : ℕ → K
  | 0 => d.m^2/(d.a*d.b)^2
  | 1 | 12 => d.q*d.m^3/d.a
  | 2 | 13 => d.q*d.m^3/d.b
  | 3 => d.q*d.m^3/(d.a*d.b)
  | 4 => (d.p*d.q*d.m^2)^2/(d.a*d.b)
  | 5 => d.m*(d.p*d.q*d.m^2)^2/d.a
  | 6 => d.m*(d.p*d.q*d.m^2)^2/d.b
  | 7 => d.m*(d.p*d.q*d.m^2)^2/(d.a*d.b)
  | 8 => (d.p*d.q*d.m^2)^3/d.a
  | 9 => (d.p*d.q*d.m^2)^3/d.b
  | 10 => (d.p*d.q*d.m^2)^3/(d.a*d.b)
  | 11 => d.m^2/(d.a*d.b)
  | _ => 1

def refineMass (d : Gauge K) (δ : K) (i : ℕ) :=
  mass d i/(if i=12 then δ^2 else δ)

#print axioms point
#print axioms bend
#print axioms mass
#print axioms refineMass
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Mid
