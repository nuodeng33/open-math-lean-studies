import FirstPeakFifthLowMap

/-! The exact domain model factors through the seventh-order quotient. The nonretained labels and the full independent prefix are discarded only after proving their divisibility. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Fifth.Calc
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet Tail
noncomputable section
set_option maxHeartbeats 30000000
set_option maxRecDepth 64000
open IsLocalRing FiniteLayer Semilinear StagesB MF25.BGenericSquare
def labelExpr (j : ℕ) :=
  if j=30 then sym 0 2 else if j=28 then sym 2 4 else if j=26 then sym 3 6 else nul

theorem label_check :
    (List.range 31).all (fun i => Expr.agrees 6 (slot Y i) (labelExpr i))=true := by decide +kernel

variable {R : Type} [CommRing R] [Algebra ℚ R] (v : ℕ → R)

theorem sym_eq (i n : ℕ) (hi : i<42) (hn : n<64) :
    (sym i n).read v=v 0^n*v (i+1) := value_atom _ hi hn

theorem as_target [Nontrivial R] (nil : v 0^(6+1)=0) :
    poly v Y=NormalB.target (fun i => (labelExpr i.val).read v) := by
  rw [←NormalB.centered_series (centered v (by decide) topY)]
  apply congrArg NormalB.target
  funext i
  change (poly v Y).coeff i.val=_
  rw [←slot_read]
  exact Expr.eq_of_agrees v nil
    (List.all_eq_true.mp label_check i.val (List.mem_range.mpr i.isLt))

variable {K : Type} [Field K] [CharZero K] {A : ValuationSubring K}
  {Y0 : K[X]} {w : RowInput K} {u : K}

def vector (Y0 : K[X]) (w : RowInput K) (u : K) : ℕ → K
  | 0 => u
  | 1 => Y0.coeff 30/u^2
  | 3 => Y0.coeff 28/u^4
  | 4 => Y0.coeff 26/u^6
  | 5 => w.d
  | 6 => w.f/u^6
  | 7 => w.t⁻¹*w.r/u^3
  | 8 => (w.t⁻¹)^2*w.c/u^3
  | 9 => (3*Y0.coeff 29-8*w.b)/u^3
  | 10 => w.t⁻¹/u^6
  | _ => 0

structure Window (A : ValuationSubring K) (Y0 : K[X]) (w : RowInput K) (u : K) : Prop where
  model : Model A.valuation Y0 w
  nz : u≠0
  sm : A.valuation u<1
  g : w.g=1
  ok : ∀ i, A.valuation (vector Y0 w u i)≤1
  y : ∀ i : Fin 31, i.val≠30 → i.val≠28 → i.val≠26 →
    A.valuation (Y0.coeff i.val)≤A.valuation u^7
  p : A.valuation (entry Y0 w)≤A.valuation u^7
  x : A.valuation (w.t⁻¹*w.s)≤A.valuation u^7
  k : A.valuation (3*Y0.coeff 30-8*w.a)≤A.valuation u^7

namespace Window
variable (h : Window A Y0 w u)
def vec (h : Window A Y0 w u) (i : ℕ) := liftTo A _ (h.ok i)
def X0 (h : Window A Y0 w u) := liftTo A _ (h.x.trans (pow_le_one₀ zero_le h.sm.le))
def P0 (h : Window A Y0 w u) := liftTo A _ (h.p.trans (pow_le_one₀ zero_le h.sm.le))
def R0 (h : Window A Y0 w u) := h.vec 0^3*h.vec 7
def Z0 (h : Window A Y0 w u) := h.vec 0^6*h.vec 10
def Q0 (h : Window A Y0 w u) := h.vec 0^3*h.vec 8

variable [Algebra ℚ A]
def part (h : Window A Y0 w u) := trial h.model.overY (h.model.overW 0 0 h.X0 h.R0) h.P0

theorem up : h.part.transport A.subtype=Thin.input Y0 w w.t⁻¹ ∧
    A.subtype h.Z0=w.t⁻¹ ∧ A.subtype h.Q0=(w.t⁻¹)^2*w.c := by
  have eq (x : K) (j : ℕ) : u^j*(x/u^j)=x := mul_div_cancel₀ _ (pow_ne_zero _ h.nz)
  have k := trial_map (rat A.subtype) h.model.overY_top (h.model.overW 0 0 h.X0 h.R0) h.P0
  change h.part.transport A.subtype=trial (h.model.overY.map A.subtype)
    (mapInput (rat A.subtype) (h.model.overW 0 0 h.X0 h.R0)) (entry Y0 w) at k
  rw [h.model.overY_up,h.model.overW_up] at k
  refine ⟨?_,?_,?_⟩
  · rw [k,show (h.R0:K)=w.t⁻¹*w.r from eq _ 3]
    rfl
  · exact eq _ 6
  exact eq _ 3

theorem models : Models h.vec h.part h.Z0 h.Q0 := by
  intro S _ _ _ φ nil
  let y (i : Fin 31) := liftTo A (Y0.coeff i.val) (h.model.small i).le
  let v := φ ∘ h.vec
  have low {c : A} (l : A.valuation (c:K)≤A.valuation u^7) : φ c=0 := by
    have b : A.valuation ((c:K)/u^7)≤1 := by
      rw [map_div₀,div_le_one₀ (A.valuation.pos_iff.mpr (pow_ne_zero _ h.nz)),map_pow]
      exact l
    have rep : c=h.vec 0^7*liftTo A _ b := Subtype.ext
      (show (c:K)=u^7*((c:K)/u^7) from (mul_div_cancel₀ _ (pow_ne_zero _ h.nz)).symm)
    rw [rep,map_mul,map_pow,show φ (h.vec 0)^7=0 from nil,zero_mul]
  have eq (x : K) (j : ℕ) : u^j*(x/u^j)=x := mul_div_cancel₀ _ (pow_ne_zero _ h.nz)
  have t30 : y 30=h.vec 0^2*h.vec 1 := Subtype.ext (eq _ 2).symm
  have t28 : y 28=h.vec 0^4*h.vec 3 := Subtype.ext (eq _ 4).symm
  have t26 : y 26=h.vec 0^6*h.vec 4 := Subtype.ext (eq _ 6).symm
  have label : φ ∘ y=fun i => (labelExpr i.val).read v := by
    funext i
    rw [Function.comp_apply,labelExpr]
    split
    · rename_i d
      rw [show i=30 by ext;exact d,t30,map_mul,map_pow,sym_eq _ _ _ (by decide) (by decide)]
      rfl
    rename_i d
    split
    · rename_i e
      rw [show i=28 by ext;exact e,t28,map_mul,map_pow,sym_eq _ _ _ (by decide) (by decide)]
      rfl
    rename_i e
    split
    · rename_i f'
      rw [show i=26 by ext;exact f',t26,map_mul,map_pow,sym_eq _ _ _ (by decide) (by decide)]
      rfl
    rename_i f'
    rw [zero_read]
    exact low (h.y i d e f')
  have m : h.model.overY.map φ.toRingHom=poly v Y := by
    change (NormalB.target y).map φ.toRingHom=_
    rw [NormalB.target_map,as_target v nil]
    exact congrArg NormalB.target label
  let W0 := h.model.overW 0 0 h.X0 h.R0
  have k0 : φ (3*y 30-8*W0.a)=0 := low h.k
  have l0 : 3*y 29-8*W0.b=h.vec 0^3*h.vec 9 := Subtype.ext (eq _ 3).symm
  have g0 : W0.g=1 := Subtype.ext h.g
  have f0 : W0.f=h.vec 0^6*h.vec 6 := Subtype.ext (eq _ 6).symm
  have r0 : φ (y 29)=0 := low (h.y 29 (by decide) (by decide) (by decide))
  rw [map_sub,map_mul,map_mul,t30,map_mul,map_pow,map_ofNat,map_ofNat] at k0
  have b0 := congrArg φ l0
  rw [map_sub,map_mul,map_mul,r0,map_mul,map_pow,map_ofNat,map_ofNat,mul_zero] at b0
  have scale : algebraMap ℚ S 8=(8:S) := map_ofNat _ _
  have cancel : IsUnit (8:S) := scale ▸ (isUnit_iff_ne_zero.mpr (by norm_num : (8:ℚ)≠0)).map
    (algebraMap ℚ S)
  have a0 : φ W0.a=a.read v := by
    apply cancel.mul_left_cancel
    rw [a,Expr.read_mul,num_read,sym_eq _ _ _ (by decide) (by decide),←mul_assoc,←scale,←map_mul,
      show (8:ℚ)*(3/8)=3 by norm_num,scale,map_ofNat]
    exact (sub_eq_zero.mp k0).symm
  have b1 : φ W0.b=b.read v := by
    apply cancel.mul_left_cancel
    rw [b,Expr.read_mul,num_read,sym_eq _ _ _ (by decide) (by decide),←mul_assoc,←scale,←map_mul,
      show (8:ℚ)*(-1/8)= -1 by norm_num,scale,map_neg,map_one,neg_one_mul]
    exact (eq_neg_of_add_eq_zero_left (show (8:S)*φ W0.b+v 0^3*v 9=0 by
      change 8*φ W0.b+φ (h.vec 0)^3*φ (h.vec 9)=0
      linear_combination -b0))
  have w0 : mapInput φ W0=data v := by
    have x0 : φ W0.s=0 := low h.x
    have z0 : φ W0.r=v 0^3*v 7 := by
      change φ (h.vec 0^3*h.vec 7)=_
      rw [map_mul,map_pow];rfl
    change (⟨φ W0.a,φ W0.b,φ W0.d,φ W0.f,φ W0.g,φ 0,φ 0,φ 0,φ 0,
      φ W0.s,φ W0.r⟩ : RowInput S)=_
    rw [a0,b1,x0,z0,f0,g0,map_one,map_zero,map_mul,map_pow,data,d,f,r,
      sym_eq _ _ _ (by decide) (by decide),sym_eq _ _ _ (by decide) (by decide),
      sym_eq _ _ _ (by decide) (by decide),pow_zero,one_mul]
    rfl
  refine ⟨?_,?_,?_⟩
  · change (trial h.model.overY W0 h.P0).transport φ.toRingHom=point v
    rw [trial_map φ h.model.overY_top,m,w0,show φ h.P0=0 from low h.p]
    rfl
  · rw [Z0,map_mul,map_pow,z,sym_eq _ _ _ (by decide) (by decide)];rfl
  rw [Q0,map_mul,map_pow,q,sym_eq _ _ _ (by decide) (by decide)];rfl

#print axioms up
#print axioms models
end Window
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Fifth.Calc
