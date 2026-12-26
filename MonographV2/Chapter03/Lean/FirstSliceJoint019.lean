import FirstSliceCover019
import Mathlib.Algebra.Polynomial.RingDivision
import FirstSliceUnit019
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! A single finite polynomial cover for the remaining nonzero
coordinates. Five variables account for d,x,f and the inverses of
9x and 11f. The inverse of x itself is nine times the first inverse.
The two guard equations enforce the intended open subset. -/
namespace MultiplicationBudget.BReflection.TransferWide.System019.Cut.Slice
noncomputable section
set_option maxHeartbeats 3900000
set_option maxRecDepth 30000
namespace Base

abbrev Ring31 := MvPolynomial (Fin 5) (ZMod 31)
def coords : Formal.Data Ring31 :=
  ⟨MvPolynomial.X 0,MvPolynomial.X 1,MvPolynomial.X 2,9*MvPolynomial.X 3,
    MvPolynomial.X 3,MvPolynomial.X 4⟩

def guards : Ideal Ring31 :=
  Ideal.span {9*coords.x*coords.ix-1,11*coords.f*coords.jf-1}

def finiteTest := Patch.Cover (Formal.system coords) (Formal.rhs coords) guards

variable {K : Type} [Field K]

theorem guard_equations (φ : Ring31 →+* K) :
    guards ≤ RingHom.ker φ ↔ 9*φ coords.x*φ coords.ix=1 ∧ 11*φ coords.f*φ coords.jf=1 := by
  simp [guards,Ideal.span_le,Set.insert_subset_iff,RingHom.mem_ker,sub_eq_zero,map_ofNat]

private theorem read_inverse {a b : K} (h : a*b=1) : b=a⁻¹ := by
  have ha : a≠0 := by intro hz; rw [hz,zero_mul] at h;exact zero_ne_one h
  calc b = a⁻¹*(a*b) := (inv_mul_cancel_left₀ ha _).symm
       _ = a⁻¹ := by rw [h,mul_one]

def decode (φ : Ring31 →+* K) (h : guards ≤ RingHom.ker φ) : Formal.Point coords K where
  φ := φ
  hx := by
    have he := ((guard_equations φ).mp h).1
    apply read_inverse
    rw [show coords.xi=9*coords.ix by rfl,map_mul,map_ofNat]
    rw [←mul_assoc,mul_comm (φ coords.x)]
    exact he
  hi := read_inverse ((guard_equations φ).mp h).1
  hj := read_inverse ((guard_equations φ).mp h).2

theorem nz (φ : Ring31 →+* K) (h : guards ≤ RingHom.ker φ) :
    φ coords.x≠0 ∧ φ coords.f≠0 := by
  obtain ⟨hx,hf⟩ := (guard_equations φ).mp h
  constructor
  · intro e
    rw [e,mul_zero,zero_mul] at hx
    exact zero_ne_one hx
  · intro e
    rw [e,mul_zero,zero_mul] at hf
    exact zero_ne_one hf

theorem descend {L : Type} [Field L] [Algebra K L] {I J : Type} [Fintype J]
    (M : Matrix I J K) (b : I → K)
    (h : ∃ v : J → L, (M.map (algebraMap K L)).mulVec v=algebraMap K L ∘ b) :
    ∃ v : J → K, M.mulVec v=b := by
  obtain ⟨v,hv⟩ := h
  have hinj : Function.Injective (Algebra.linearMap K L) := (algebraMap K L).injective
  obtain ⟨r,hr⟩ := LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.mpr hinj)
  have hr' (a : K) : r (algebraMap K L a)=a :=
    congrArg (fun g : K →ₗ[K] K => g a) hr
  refine ⟨r ∘ v,?_⟩
  funext i
  have e := congrArg r (congrFun hv i)
  rw [Matrix.mulVec_apply_eq_sum,map_sum,Function.comp_apply,hr'] at e
  rw [Matrix.mulVec_apply_eq_sum,← e]
  apply Finset.sum_congr rfl
  intro j _
  rw [Function.comp_apply,Matrix.map_apply,← Algebra.smul_def,map_smul,smul_eq_mul]

theorem field_point [CharP K 31] [Algebra (ZMod 31) K] [IsAlgClosed K]
    (h : (1:Poly) ∈ ideal) (φ : Ring31 →+* K) (hg : guards ≤ RingHom.ker φ) :
    ∃ v : Col → K, ((Formal.system coords).map φ).mulVec v=φ ∘ Formal.rhs coords := by
  obtain ⟨hx,hf⟩ := nz φ hg
  have ha := (unit_pairs K).mp h |>.2.2.2 (φ coords.x) (φ coords.f) hx hf
  have ex := (OverD.all_d_iff _ _).mpr ha (φ coords.d)
  let p := decode φ hg
  change ∃ v : Col → K, ((Formal.system coords).map p.φ).mulVec v=p.φ ∘ Formal.rhs coords
  rw [Formal.at_system p,Formal.at_rhs p]
  exact ((Formal.image p).linear_system (primary_linear _ _ _)).mp ex

theorem necessity (h : (1:Poly) ∈ ideal) : finiteTest := by
  apply Patch.complete
  intro F _ φ hg
  let L := AlgebraicClosure F
  let ψ := (algebraMap F L).comp φ
  let α : ZMod 31 →+* L := ψ.comp MvPolynomial.C
  let : Algebra (ZMod 31) L := α.toAlgebra
  let : Fact (Nat.Prime 31) := ⟨by decide⟩
  let : CharP L 31 := charP_of_injective_algebraMap (algebraMap (ZMod 31) L).injective 31
  have hp : guards ≤ RingHom.ker ψ := by
    intro a ha
    change algebraMap F L (φ a)=0
    rw [show φ a=0 from hg ha,map_zero]
  exact descend (L:=L) _ _ (field_point h ψ hp)

def values (x f d : K) : Fin 5 → K := ![d,x,f,(9*x)⁻¹,(11*f)⁻¹]

theorem sufficiency [CharP K 31] [Algebra (ZMod 31) K] [IsAlgClosed K]
    (h : finiteTest) (x f : K) (hx : x≠0) (hf : f≠0) : OverD.allExcluded x f := by
  rw [←OverD.all_d_iff]
  intro d
  have h₉ : (9:K)≠0 := by
    have e : ((9:ℕ):K)≠0 := mt (CharP.cast_eq_zero_iff K 31 9).mp (by decide)
    simpa using e
  have h₁₁ : (11:K)≠0 := by
    have e : ((11:ℕ):K)≠0 := mt (CharP.cast_eq_zero_iff K 31 11).mp (by decide)
    simpa using e
  let φ : Ring31 →+* K := (MvPolynomial.aeval (R:=ZMod 31) (values x f d)).toRingHom
  have value (i : Fin 5) : φ (MvPolynomial.X i)=values x f d i := MvPolynomial.aeval_X (R:=ZMod 31) (values x f d) i
  have hg : guards ≤ RingHom.ker φ := by
    rw [guard_equations]
    simp only [coords,value]
    exact ⟨mul_inv_cancel₀ (mul_ne_zero h₉ hx),mul_inv_cancel₀ (mul_ne_zero h₁₁ hf)⟩
  let p := decode φ hg
  have hpt : Formal.image p=primary d x f := by
    change primary (φ coords.d) (φ coords.x) (φ coords.f)=_
    simp only [coords,value]
    rfl
  have hsol := Patch.sound _ _ h K p.φ hg
  rw [Formal.at_system p,Formal.at_rhs p,hpt] at hsol
  exact ((primary d x f).linear_system (primary_linear _ _ _)).mpr hsol

theorem finite_criterion (F : Type) [Field F] [CharP F 31] [IsAlgClosed F]
    [Algebra (ZMod 31) F] :
    (1 : Poly) ∈ ideal ↔
      (¬∃ z : ℕ → F, equations z ∧ z 1=0) ∧
      (¬∃ z : ℕ → F, equations z ∧ D z=0) ∧
      (¬∃ z : ℕ → F, equations z ∧ z 2=0) ∧ finiteTest := by
  constructor
  · intro h
    obtain ⟨h₁,h₂,h₃,_⟩ := (unit_pairs F).mp h
    exact ⟨h₁,h₂,h₃,necessity h⟩
  · rintro ⟨h₁,h₂,h₃,ht⟩
    exact (unit_pairs F).mpr ⟨h₁,h₂,h₃,sufficiency ht⟩

#print axioms guard_equations
#print axioms descend
#print axioms field_point
#print axioms necessity
#print axioms sufficiency
#print axioms finite_criterion
end Base
end
end MultiplicationBudget.BReflection.TransferWide.System019.Cut.Slice

/-! The three branch targets use the original eleven words followed
by exactly one appended equation. The fourth obligation is the finite
cover of the nonzero chart in five variables with two affine guards. -/
namespace MultiplicationBudget.BReflection.TransferWide.System019.Cut.Slice.Base
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 26000

def axisWord : ℕ := 0x80001
def singWord : ℕ :=
  0x4000000080000000000002000000b00000000000001000008000000000000000800020000000000000000400400000000000000000007
def zeroWord : ℕ := 0x1000001

def branch (r : ℕ) : Ideal Poly :=
  Ideal.span (Reduction.generators 31 10 2502 (orig ++ [r]))

variable {K : Type} [Field K]

theorem axis_value (z : ℕ → K) :
    evalSPoly 10 z (unpackSPoly 2502 axisWord)=z 1 := by
  rw [show unpackSPoly 2502 axisWord=[(32,1)] by decide +kernel]
  norm_num [evalSPoly,evalMKey]

theorem singular_value (z : ℕ → K) :
    evalSPoly 10 z (unpackSPoly 2502 singWord)=D z := by
  rw [show unpackSPoly 2502 singWord=[(0,7),(1,4),(32,2),(1024,8),(32768,11),(1048576,8)]
    by decide +kernel]
  norm_num [evalSPoly,evalMKey,D]
  ring

theorem zero_value (z : ℕ → K) :
    evalSPoly 10 z (unpackSPoly 2502 zeroWord)=z 2 := by
  rw [show unpackSPoly 2502 zeroWord=[(1024,1)] by decide +kernel]
  norm_num [evalSPoly,evalMKey]

theorem branch_iff (F : Type) [Field F] [CharP F 31] [Algebra (ZMod 31) F] [IsAlgClosed F]
    (r : ℕ) :
    (1:Poly) ∈ branch r ↔ ¬∃ z : ℕ → F, equations z ∧ evalSPoly 10 z (unpackSPoly 2502 r)=0 := by
  rw [branch,Reduction.geometric_unit F 31 10 2502 (orig++[r])]
  simp only [equations,List.forall_mem_append,List.forall_mem_singleton]

theorem joint_criterion :
    (1:Poly) ∈ ideal ↔
      (1:Poly) ∈ branch axisWord ∧ (1:Poly) ∈ branch singWord ∧
      (1:Poly) ∈ branch zeroWord ∧ finiteTest := by
  let : Fact (Nat.Prime 31) := ⟨by decide⟩
  let F := AlgebraicClosure (ZMod 31)
  let : CharP F 31 := charP_of_injective_algebraMap (algebraMap (ZMod 31) F).injective 31
  rw [finite_criterion F,branch_iff F axisWord,branch_iff F singWord,branch_iff F zeroWord]
  simp only [axis_value,singular_value,zero_value]

#print axioms axis_value
#print axioms singular_value
#print axioms zero_value
#print axioms branch_iff
#print axioms joint_criterion
end
end MultiplicationBudget.BReflection.TransferWide.System019.Cut.Slice.Base

/-! Translate d so that the remaining denominator has a single slope
parameter. The slope-zero case is controlled by a conic in x and f. -/
namespace MultiplicationBudget.BReflection.TransferWide.System019.Cut.Slice
noncomputable section
open scoped Polynomial
set_option maxHeartbeats 2700000
set_option maxRecDepth 25000
namespace Guard
variable {K : Type} [Field K]

def u (d x f : K) := d-15*x-20-22*f
def conic (x f : K) := 6*f^2+10*x^2+1
def intercept (d x f : K) := u d x f*(4*u d x f+19)+conic x f

variable [CharP K 31]

theorem shear (z : ℕ → K) :
    E z = u (z 0) (z 1) (z 2)*(22*z 3+4*u (z 0) (z 1) (z 2)+19)+
      conic (z 1) (z 2)+13*z 2*D z := by
  have hp : (31:K)=0 := by simpa using CharP.cast_eq_zero K 31
  unfold E D u conic
  linear_combination (4*z 0*z 1+4*z 0*z 2+5*z 0-29*z 1^2-86*z 1*z 2+11*z 1*z 3-
    68*z 1-66*z 2^2+11*z 2*z 3-3*z 2*z 4-103*z 2+15*z 3-39)*hp

theorem first_zero (d x f y : K) (hf : f≠0) : E ((primary d x f).point y)=0 := by
  have h11 : (11:K)≠0 := by
    have e : ((11:ℕ):K)≠0 := mt (CharP.cast_eq_zero_iff K 31 11).mp (by decide)
    simpa using e
  have e : (primary d x f).five y=openF ![d,x,f,y] := on_primary ![d,x,f,y]
  rw [point,e,first_relation]
  change coeffH d x*y+restE d x+11*f*(-(coeffH d x*y+restE d x)/(11*f))=0
  rw [mul_div_cancel₀ _ (mul_ne_zero h11 hf),add_neg_cancel]

theorem denominator (d x f y : K) (hf : f≠0) :
    13*f*ev y (primary d x f).den = -(22*u d x f*y+intercept d x f) := by
  have he := first_zero d x f y hf
  rw [shear] at he
  change u d x f*(22*ev y Polynomial.X+4*u d x f+19)+conic x f+
    13*f*D ((primary d x f).point y)=0 at he
  rw [ev_var] at he
  rw [eval_den,intercept]
  linear_combination he

theorem vanishing (d x f y : K) (hf : f≠0) :
    ev y (primary d x f).den=0 ↔ 22*u d x f*y+intercept d x f=0 := by
  have h₁₃ : (13:K)≠0 := by
    have e : ((13:ℕ):K)≠0 := mt (CharP.cast_eq_zero_iff K 31 13).mp (by decide)
    simpa using e
  have he := congrArg (fun r : K => r=0) (denominator d x f y hf)
  rw [mul_eq_zero,or_iff_right (mul_ne_zero h₁₃ hf),neg_eq_zero] at he
  exact Iff.of_eq he

def powerTest (d x f : K) : Prop :=
  let g := (primary d x f).common
  (u d x f=0 ∧ (conic x f=0 ∨ IsUnit g)) ∨
  (u d x f≠0 ∧ ∃ k ≤ g.natDegree+1,
    Associated g ((Polynomial.X-Polynomial.C (-intercept d x f/(22*u d x f)))^k))

theorem power_criterion [IsAlgClosed K] (d x f : K) (hf : f≠0) :
    (primary d x f).excluded ↔ powerTest d x f := by
  rw [excluded,←root_inclusion]
  simp_rw [vanishing d x f _ hf]
  unfold powerTest
  by_cases hu : u d x f=0
  · by_cases h : conic x f=0
    · simp [intercept,hu,h]
    have hi := root_inclusion (primary d x f).common (1 : K[X])
    simp only [map_one,one_pow,←isUnit_iff_dvd_one] at hi
    simpa [intercept,hu,h] using hi
  · have h₂₂ : (22:K)≠0 := by
      have e : ((22:ℕ):K)≠0 := mt (CharP.cast_eq_zero_iff K 31 22).mp (by decide)
      simpa using e
    let r := -intercept d x f/(22*u d x f)
    have e (y : K) : 22*u d x f*y+intercept d x f=0 ↔
        ev y (Polynomial.X-Polynomial.C r)=0 := by
      rw [map_sub,ev_var,ev_const,sub_eq_zero]
      unfold r
      rw [eq_div_iff (mul_ne_zero h₂₂ hu),mul_comm y,eq_neg_iff_add_eq_zero]
    simp_rw [e,root_inclusion,dvd_prime_pow (Polynomial.prime_X_sub_C r)]
    simp [hu,r]

theorem flat_excluded (x f : K) (hf : f≠0) (h : conic x f=0) :
    ∀ y, D ((primary (15*x+20+22*f) x f).point y)=0 := by
  intro y
  rw [←eval_den,(vanishing _ _ _ y hf)]
  unfold intercept u
  rw [h]
  ring

#print axioms shear
#print axioms denominator
#print axioms vanishing
#print axioms power_criterion
#print axioms flat_excluded
end Guard
end
end MultiplicationBudget.BReflection.TransferWide.System019.Cut.Slice
