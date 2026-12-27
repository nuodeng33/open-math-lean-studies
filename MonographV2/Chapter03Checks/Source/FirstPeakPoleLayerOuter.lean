import FirstPeakPoleLayerCoordinates

/-! Unpack the signed parameter and the independent ordered coefficients at both scaling factors. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing MF25.ReflectionSixthPacket Source
namespace PolarLayer
open FiniteLayer Weighted
variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K} {ρ : K} {Y : K[X]} {w : RowInput K}

def depth (s t : Side) (u v : K) := u^level s*v^level t
def slope (s t : Side) (u v : K) := u^min (3*level s) 6*v^min (3*level t) 6

variable (s t : Side) (u v : K) (x : Fin 9 → K) (y : Fin 31 → K) (η : K)

omit [CharZero K] [Algebra PencilField K] in
theorem code_slot (i : Fin 31) (hi : i.val≠29) :
    code x y η (Calc.targetIndex i.val)=y i := by
  fin_cases i <;> first | rfl | exact (hi rfl).elim

theorem tail_degree (j : ℕ) (hj : 11≤j) : Weighted.degree s j=0 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [Nat.add_comm]
  cases s <;> rfl

omit [CharZero K] [Algebra PencilField K] in
theorem code_tail (j : ℕ) (hj : 11≤j) :
    launch s t u v (code x y η) j=code x y η j := by
  rw [launch,advance,tail_degree _ j hj,tail_degree _ j hj,pow_zero,pow_zero,one_mul,one_mul]

omit [CharZero K] [Algebra PencilField K] in
theorem code_odd (h : u*v≠0) (r : K) :
    let L := launch s t u v (code x y (r/(u*v)^3))
    L 0^3*L 16=r := by
  dsimp only
  rw [start _ _ _ _ _ rfl,code_tail _ _ _ _ _ _ _ 16 (by decide)]
  exact mul_div_cancel₀ _ (pow_ne_zero _ h)

theorem code_labels (h : Prepared A ρ Y w) (hc : CenteredAtZero A.valuation) (hz : u*v≠0) :
    NormalB.target (Calc.labels
      (launch s t u v (code x (labelsAt ρ (u*v)) (Y.coeff 29/(u*v)^3))))=Y := by
  refine Eq.trans ?_ (labels_eq h hc hz 0 (fun _ => 0))
  apply congrArg NormalB.target
  funext i
  rw [Calc.labels,code_odd _ _ _ _ _ _ hz,Direction.labels,targetWord]
  by_cases last : i.val=29
  · simp [last]
  have le : 11≤Calc.targetIndex i.val := by unfold Calc.targetIndex;split_ifs <;> omega
  rw [ite_eq_right last,ite_eq_right last,start _ _ _ _ _ rfl,
    code_tail _ _ _ _ _ _ _ _ le,code_slot _ _ _ _ last,pack_slot]
  unfold FiniteLayer.weight
  split <;> rfl

omit [CharZero K] in
theorem code_shift (hz : u*v≠0) :
    let L := launch s t u v (code x (labelsAt ρ (u*v)) η)
    2*(L 0^2*L 11)-L 0^2*L 12=shift ρ := by
  dsimp only
  rw [start _ _ _ _ _ rfl,code_tail _ _ _ _ _ _ _ 11 (by decide),
    code_tail _ _ _ _ _ _ _ 12 (by decide)]
  change 2*((u*v)^2*((ρ/(u*v))^2*label K 30))-(u*v)^2*((ρ/(u*v))^2*label K 27)=_
  rw [←mul_assoc ((u*v)^2),←mul_assoc ((u*v)^2),←mul_pow,mul_div_cancel₀ _ hz,shift]
  ring

omit [CharZero K] [Algebra PencilField K] in
theorem code_factor (i k : ℕ) (hk : ∀ p, k+Weighted.degree p i=level p*k) :
    (u*v)^k*launch s t u v (code x y η) i=depth s t u v^k*code x y η i := by
  rw [launch,advance,depth,mul_pow,←mul_assoc,mul_mul_mul_comm,←pow_add,←pow_add,hk,hk,
    mul_pow,pow_mul,pow_mul]

omit [CharZero K] [Algebra PencilField K] in
theorem code_slope :
    (u*v)^3*launch s t u v (code x y η) 2=slope s t u v*x 1 := by
  have e (p : Side) : 3+Weighted.degree p 2=min (3*level p) 6 := by cases p <;> rfl
  rw [launch,advance,mul_pow,←mul_assoc,mul_mul_mul_comm,←pow_add,←pow_add,e,e]
  rfl

#print axioms code_slot
#print axioms code_labels
#print axioms code_shift
#print axioms code_factor
#print axioms code_slope
end PolarLayer
end
end MultiplicationBudget.BReflection.GeometricMass.Peak

/-! Read all original coordinates back, including the shifted coefficients and the three measured odd ratios. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing MF25.ReflectionSixthPacket Source
namespace PolarLayer
open FiniteLayer Weighted
variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K} {ρ : K} {Y : K[X]} {w : RowInput K}

variable (s t : Side) {u v : K} (x : Fin 9 → K)

theorem decode_rows (h : Prepared A ρ Y w) (hc : CenteredAtZero A.valuation)
    (hz : u*v≠0)
    (e : Represents ρ Y w (u*v) (depth s t u v) (slope s t u v) x) :
    let y := labelsAt ρ (u*v)
    let η := Y.coeff 29/(u*v)^3
    Calc.full (launch s t u v (code x y η)) w.c=w := by
  let y := labelsAt ρ (u*v)
  let η := Y.coeff 29/(u*v)^3
  let L := launch s t u v (code x y η)
  let δ := depth s t u v
  have odd := (order29 h hc).1
  have a : w.a-shift ρ*(1/3)=δ^2*x 0 := e 0
  have b : w.b/Y.coeff 29-2/5-shift ρ*0=slope s t u v*x 1 := e 1
  have d : w.d-shift ρ*0=δ*x 2 := e 2
  have r : w.s-shift ρ*0=δ*x 3 := e 3
  have g : w.g/Y.coeff 29-shift ρ*0=(u*v)^4*x 4 := e 4
  have l : w.x-shift ρ*0=δ*x 5 := e 5
  have q : w.t-shift ρ*(1/18)=δ^2*x 6 := e 6
  have m : w.u-shift ρ*(1/9)=δ^2*x 7 := e 7
  have n : w.r/Y.coeff 29-shift ρ*0=δ^2*x 8 := e 8
  simp only [mul_zero,sub_zero] at b d r g l n
  have sq (i : ℕ) (hi : i=1 ∨ i=7 ∨ i=8 ∨ i=10) :
      (u*v)^2*L i=δ^2*code x y η i := by
    apply code_factor
    intro p
    rcases hi with rfl|rfl|rfl|rfl <;> cases p <;> rfl
  have lin (i : ℕ) (hi : i=3 ∨ i=4 ∨ i=6) : (u*v)*L i=δ*code x y η i := by
    simpa only [pow_one] using code_factor s t u v x y η i 1
      (by intro p;rcases hi with rfl|rfl|rfl <;> cases p <;> rfl)
  have f : L 5=x 4 := by
    have k (p : Side) : Weighted.degree p 5=0 := by cases p <;> rfl
    unfold L
    rw [launch,advance,k,k,pow_zero,pow_zero,one_mul,one_mul]
    rfl
  have oa : (u*v)^2*L 1+1/3*shift ρ=w.a := by
    rw [sq 1 (by decide)]
    change δ^2*x 0+_ = _
    rw [←a];ring
  have oq : (u*v)^2*L 7+1/18*shift ρ=w.t := by
    rw [sq 7 (by decide)]
    change δ^2*x 6+_ = _
    rw [←q];ring
  have om : (u*v)^2*L 8+1/9*shift ρ=w.u := by
    rw [sq 8 (by decide)]
    change δ^2*x 7+_ = _
    rw [←m];ring
  have ol : (u*v)^2*L 10=w.r/Y.coeff 29 := (sq 10 (by decide)).trans n.symm
  have od : (u*v)*L 3=w.d := (lin 3 (by decide)).trans d.symm
  have os : (u*v)*L 4=w.s := (lin 4 (by decide)).trans r.symm
  have ox : (u*v)*L 6=w.x := (lin 6 (by decide)).trans l.symm
  have ob : (u*v)^3*L 2=slope s t u v*x 1 := code_slope _ _ _ _ _ _ _
  have ey : L 0^3*L 16=Y.coeff 29 := code_odd _ _ _ _ _ _ hz _
  have es : 2*(L 0^2*L 11)-L 0^2*L 12=shift ρ := code_shift _ _ _ _ _ _ hz
  have ez : L 0=u*v := start s t u v _ rfl
  change Calc.full L w.c=w
  rw [Calc.coordinates,ey,es,ez,oa,oq,om,ob,←b,sub_add_cancel,od,os,ox,ol,f,←g,
    mul_div_cancel₀ _ odd,mul_div_cancel₀ _ odd,mul_div_cancel₀ _ odd,←h.unit]

#print axioms decode_rows
end PolarLayer
end
end MultiplicationBudget.BReflection.GeometricMass.Peak

/-! Lift both scales, all labels, the genuine odd parameter and the inverse of the pole into the same valuation ring. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing MF25.ReflectionSixthPacket Source
namespace PolarLayer
open FiniteLayer Weighted
variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K} {ρ : K} {Y : K[X]} {w : RowInput K}
variable (h : Prepared A ρ Y w) (hc : CenteredAtZero A.valuation)
    (hp : 1<A.valuation w.c)
include h hc hp

theorem physical_witness [Algebra ℚ A] [CharZero (ResidueField A)] (s t : Side) (u v : A)
    (hu : A.valuation (u:K)<1) (ge : A.valuation ρ≤A.valuation ((u:K)*(v:K))) (x : Fin 9 → A)
    (e : Represents ρ Y w ((u:K)*(v:K)) (depth s t (u:K) (v:K)) (slope s t (u:K) (v:K))
      (A.subtype ∘ x)) :
    ∃ k : ℕ → A,
      Weighted.Witness (rat A.subtype) (rat (residue A)) A.valuation s t u v k w.c ∧
      residue A ∘ k=code (residue A ∘ x) (red A ∘ labelsAt ρ ((u:K)*(v:K))) 0 := by
  let z := (u:K)*(v:K)
  have pos := (A.valuation.pos_iff.mpr h.scale).trans_le ge
  have nz : z≠0 := A.valuation.pos_iff.mp pos
  have l (i : Fin 31) : A.valuation (labelsAt ρ z i)≤1 := by
    rw [label_size hc]
    exact pow_le_one₀ zero_le ((div_le_one₀ pos).mpr ge)
  let y (i : Fin 31) := liftTo A _ (l i)
  have m : A.valuation (Y.coeff 29/z^3)<1 := by
    rw [map_div₀,map_pow,div_lt_one₀ (pow_pos pos _)]
    exact (odd_small h hc).trans_le (pow_le_pow_left₀ zero_le ge _)
  let η := liftTo A _ m.le
  have cn : w.c≠0 := A.valuation.pos_iff.mp (zero_lt_one.trans hp)
  have c : A.valuation w.c⁻¹<1 := by rw [map_inv₀];exact inv_lt_one_of_one_lt₀ hp
  refine ⟨code x y η,⟨A.subtype_injective,left_ne_zero_of_mul nz,right_ne_zero_of_mul nz,
    div_ne_zero (order29 h hc).1 (pow_ne_zero _ nz),rfl,
    ((reduction A).kernel u).mp hu,⟨liftTo A _ c.le,inv_mul_cancel₀ cn,
    ((reduction A).kernel _).mp c⟩,?_⟩,?_⟩
  · dsimp only
    rw [advanced]
    change Model _ (NormalB.target (Calc.labels
      (launch s t (u:K) (v:K) (A.subtype ∘ code x y η)))) (Calc.full
      (launch s t (u:K) (v:K) (A.subtype ∘ code x y η)) w.c)
    have r : A.subtype ∘ y=labelsAt ρ ((u:K)*(v:K)) := rfl
    have a : A.subtype η=Y.coeff 29/((u:K)*(v:K))^3 := rfl
    rw [code_map,r,a,code_labels _ _ _ _ _ h hc nz,decode_rows _ _ _ h hc nz e]
    exact h.model
  have r : residue A ∘ y=red A ∘ labelsAt ρ ((u:K)*(v:K)) := funext fun j => (red_of (y j)).symm
  have a : residue A η=0 := ((reduction A).kernel _).mp m
  rw [code_map,r,a]

#print axioms physical_witness
end PolarLayer
end
end MultiplicationBudget.BReflection.GeometricMass.Peak

/-! The first set of nine leading coefficients vanishes even on the physical scale. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing MF25.ReflectionSixthPacket Source
namespace PolarLayer
open FiniteLayer Weighted
variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K} {ρ : K} {Y : K[X]} {w : RowInput K}
variable (h : Prepared A ρ Y w) (hc : CenteredAtZero A.valuation)
    (hp : 1<A.valuation w.c)
include h hc hp

theorem outer {z : K} (hz : A.valuation ρ≤A.valuation z) (lt : A.valuation z<1)
    (x : Fin 9 → A) (e : Lift.Reduction.Represents A.subtype grades (moved ρ Y w) z x) :
    ∀ i, residue A (x i)=0 := by
  let _ : CharZero (ResidueField A) := residual_charZero hc
  let _ : Algebra ℚ A := Model.ringStructure hc
  let a := liftTo A z lt.le
  have eq : (a:K)*((1:A):K)=z := mul_one z
  have r : Represents ρ Y w ((a:K)*((1:A):K))
      (depth .outer .outer (a:K) ((1:A):K)) (slope .outer .outer (a:K) ((1:A):K))
      (A.subtype ∘ x) := by
    change Represents ρ Y w (z*1) (z^1*1^1) (z^3*1^3) _
    simp only [pow_one,one_pow,mul_one]
    intro i
    have g : rates z z (z^3) i=z^grades i := by
      fin_cases i <;> first | rfl | exact (pow_one _).symm
    rw [g]
    exact e i
  obtain ⟨k,hk,f⟩ := physical_witness h hc hp .outer .outer a 1 lt (by rw [eq];exact hz) x r
  have m : allZero (residue A ∘ k) := outer_result hk
  rw [f] at m
  obtain ⟨p,q,d,s,g,l,t,u,b⟩ := m
  intro j
  fin_cases j
  · exact p
  · exact q
  · exact d
  · exact s
  · exact g
  · exact l
  · exact t
  · exact u
  exact b

theorem outer_strict [IsAlgClosed K] :
    ∀ i, A.valuation (moved ρ Y w i)<A.valuation ρ^grades i := by
  obtain ⟨x,e⟩ := (reduction A).force grades positive (moved ρ Y w) (moved_small h hc)
    ρ h.scale (fun _ ge lt u r => outer h hc hp ge.le lt u r)
  have q := outer h hc hp le_rfl h.small x e
  intro i
  rw [e i,map_mul,map_pow]
  exact mul_lt_of_lt_one_right (pow_pos (A.valuation.pos_iff.mpr h.scale) _)
    (((reduction A).kernel _).mpr (q i))

#print axioms outer
#print axioms outer_strict
end PolarLayer
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
