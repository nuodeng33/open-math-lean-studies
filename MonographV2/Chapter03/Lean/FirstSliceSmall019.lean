import FirstSliceTower019
import FirstSliceJoint019
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! A fixed four-row calculation with twenty columns over a ring of
polynomials in four parameters with two explicitly adjoined inverses.
The first two equations encoded by the quadratic quotients leave
five residuals. The four coordinates of a multiplier are independent,
including in inseparable or nonreduced fibres. -/
namespace MultiplicationBudget.BReflection.TransferWide.System019.Cut.Seed
noncomputable section
set_option maxHeartbeats 3800000
set_option maxRecDepth 30000
variable {K : Type} [CommRing K] (p : Seed K)

theorem from_quotient {F : Type} [Field F] [CharP F 31]
    (hq : p.square*p.qi=1) (hd : p.det*p.di=1) (τ : p.Second →+* F)
    (h : ∀ i, τ (p.residual i)=0) :
    ∃ z : ℕ → F, equations z := by
  let φ := τ.comp p.incl
  let t := τ p.tt
  have ht : t*t = φ p.constT + φ p.linT*t := by
    unfold t tt
    rw [←map_mul,QuadraticAlgebra.omega_mul_omega_eq_algebraMap,map_add,map_mul]
    rfl
  have h₇ := (p.quadratic φ hq hd t).mpr ht
  have hh : High (p.z φ) := (pivot_open _ ((p.x_ok φ hq).1) ((p.det_ok φ hd).1)).mpr
    ⟨p.eval_E φ,fromFive_values (p.base φ)⟩
  have hr (i : Fin 5) : row (p.affine φ t) (indices i)=0 :=
    (p.eval_residual φ hq hd τ (fun _ => rfl) i).symm.trans (h i)
  refine ⟨p.affine φ t,(eleven_rows _).mpr ⟨(high_slice _ rfl _).mpr hh,?_⟩⟩
  intro j hj h₁
  interval_cases j
  · exact hr 0
  · exact hr 1
  · exact h₇
  · exact hr 2
  · exact hr 3
  · exact hr 4

theorem small_unit [Algebra (ZMod 31) K] (hu : (1:Poly) ∈ ideal)
    (hq : p.square*p.qi=1) (hd : p.det*p.di=1) : (1:p.Second) ∈ p.smallIdeal := by
  by_contra bad
  have hn : p.smallIdeal ≠ ⊤ :=
    fun e => bad (by rw [e]; exact Submodule.mem_top)
  obtain ⟨I,hI,hle⟩ := Ideal.exists_le_maximal _ hn
  let : I.IsMaximal := hI
  let F := p.Second ⧸ I
  let : Field F := Ideal.Quotient.field I
  let τ : p.Second →+* F := Ideal.Quotient.mk I
  let φ := τ.comp p.incl
  let ι : ZMod 31 →+* F := (p.ψ φ).comp (algebraMap (ZMod 31) K)
  let : Algebra (ZMod 31) F := ι.toAlgebra
  let : Fact (Nat.Prime 31) := ⟨by decide⟩
  let : CharP F 31 := charP_of_injective_algebraMap (algebraMap (ZMod 31) F).injective 31
  have h (i : Fin 5) : τ (p.residual i)=0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (hle (Ideal.subset_span ⟨i,rfl⟩))
  obtain ⟨z,hz⟩ := p.from_quotient hq hd τ h
  exact Reduction.unit_exclusion z hz hu

def transform {L : Type} [CommRing L] (ρ : K →+* L) : Seed L :=
  ⟨ρ p.y,ρ p.f,ρ p.h,ρ p.v,ρ p.qi,ρ p.di⟩

theorem transform_square {L : Type} [CommRing L] (ρ : K →+* L) :
    (p.transform ρ).square=ρ p.square := by
  simp only [transform,square,map_add,map_mul,map_pow,map_ofNat]

theorem transform_det {L : Type} [CommRing L] (ρ : K →+* L) :
    (p.transform ρ).det=ρ p.det := by
  simp only [transform,det,map_add,map_mul,map_ofNat]

section
variable {F : Type} [Field F]
def frames (ρ : K →+* F) (v : Fin 5 → F) :=
  ρ p.y+15*v 1=v 0 ∧ ρ p.f=v 2 ∧ ρ p.h=v 3 ∧ ρ p.v=v 4

variable [CharP F 31]

theorem frame_square (ρ : K →+* F) (v : Fin 5 → F)
    (h : p.frames ρ v) (hv : E (fromFive v)=0) :
    (v 1)^2=ρ p.square := by
  rw [←p.transform_square ρ]
  obtain ⟨e,hf,hh,hu⟩ := h
  change (v 1)^2=3*(4*(ρ p.y)^2+22*ρ p.y*ρ p.h+11*ρ p.f*ρ p.v+
    14*ρ p.y+25*ρ p.h+12)
  apply (centered_equation (ρ p.y) (v 1) (ρ p.f) (ρ p.h) (ρ p.v)).mp
  rw [e,hf,hh,hu]
  exact hv

theorem frame_det (ρ : K →+* F) (v : Fin 5 → F)
    (h : p.frames ρ v) : ρ p.det=D (fromFive v) := by
  have hp : (31:F)=0 := by simpa using CharP.cast_eq_zero F 31
  obtain ⟨e,hf,hh,hu⟩ := h
  rw [←p.transform_det ρ]
  change 4*ρ p.y+8*ρ p.f+11*ρ p.h+8*ρ p.v+7=
    11*v 3+4*v 0+8*v 2+8*v 4+2*v 1+7
  rw [← e,hf,hh,hu]
  linear_combination -(2*v 1)*hp

theorem recover_first (ρ : K →+* F) (v : Fin 5 → F)
    (h : p.frames ρ v) (hv : E (fromFive v)=0) :
    ∃ φ : p.First →+* F, p.base φ=v := by
  have hs := p.frame_square ρ v h hv
  obtain ⟨e,hf,hh,hu⟩ := h
  have hm : v 1*v 1=ρ p.square+ρ 0*v 1 := by rw [←sq,hs,map_zero,zero_mul,add_zero]
  obtain ⟨φ,hφ,hx⟩ := lift_root ρ (v 1) hm
  refine ⟨φ,?_⟩
  funext i
  fin_cases i
  · change φ (p.embed p.y+15*p.xx)=v 0
    rw [map_add,map_mul,map_ofNat,show φ (p.embed p.y)=ρ p.y from hφ _,
      show φ p.xx=v 1 from hx,e]
  · exact hx
  · exact (hφ p.f).trans hf
  · exact (hφ p.h).trans hh
  · exact (hφ p.v).trans hu
end

theorem contradict_checked {F : Type} [Field F] [CharP F 31] (φ : p.First →+* F)
    (hq : p.square*p.qi=1) (hd : p.det*p.di=1) (t : F) (h : Bottom (p.affine φ t))
    (hi : (1:p.Second) ∈ p.smallIdeal) : False := by
  have h₇ : row (p.affine φ t) 7=0 := h 7 (by decide) (by decide)
  obtain ⟨τ,hτ,ht⟩ := lift_root φ t ((p.quadratic φ hq hd t).mp h₇)
  have he : p.smallIdeal ≤ RingHom.ker τ := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change τ (p.residual i)=0
    rw [p.eval_residual φ hq hd τ hτ,show τ p.tt=t from ht]
    exact h (indices i) (by fin_cases i <;> decide) (by fin_cases i <;> decide)
  have ht₁ : τ 1=0 := he hi
  exact one_ne_zero ((map_one τ).symm.trans ht₁)

theorem from_five {F : Type} [Field F] [CharP F 31]
    (hq : p.square*p.qi=1) (hd : p.det*p.di=1) (ρ : K →+* F) (v : Fin 5 → F)
    (hf : p.frames ρ v) (h : FiveTest v) : (1:p.Second) ∉ p.smallIdeal := by
  obtain ⟨_,hne,he,hc⟩ := h
  obtain ⟨φ,hφ⟩ := p.recover_first ρ v hf he
  have hv : p.z φ=fromFive v := congrArg fromFive hφ
  obtain ⟨t,ht⟩ := (eliminated_rows (fromFive v) ((fromFive v) 9) (slope (fromFive v))
    2 (show weightQ (fromFive v) 2 ≠ 0 from hne)).mpr hc
  apply p.contradict_checked φ hq hd t
  unfold affine
  rw [hv]
  exact (bottom_iff _ _ _ _).mpr ht

abbrev SmallCol := Fin 5 × Fin 4
def vector (u : Fin 4 → K) : p.Second := ⟨⟨u 0,u 1⟩,⟨u 2,u 3⟩⟩
def coord (i : Fin 4) : p.Second →+ K where
  toFun z := ![z.re.re,z.re.im,z.im.re,z.im.im] i
  map_zero' := by fin_cases i <;> simp
  map_add' _ _ := by fin_cases i <;> simp

def unitVec (j : Fin 4) := p.vector (fun i => if i=j then 1 else 0)

theorem coords_injective (a b : p.Second) (h : ∀ i, p.coord i a=p.coord i b) : a=b := by
  apply QuadraticAlgebra.ext
  · exact QuadraticAlgebra.ext (h 0) (h 1)
  · exact QuadraticAlgebra.ext (h 2) (h 3)

theorem scalar_entry (i : Fin 4) (u : Fin 4 → K) (z : p.Second) :
    p.coord i (p.vector u*z) = ∑ j : Fin 4, p.coord i (p.unitVec j*z)*u j := by
  fin_cases i <;> simp [coord,unitVec,vector,Fin.sum_univ_succ] <;> ring

def matrix : Matrix (Fin 4) SmallCol K := Matrix.of fun i j =>
  p.coord i (p.unitVec j.2*p.residual j.1)
def target (i : Fin 4) := p.coord i 1
def assemble (w : SmallCol → K) (j : Fin 5) := p.vector (fun k => w (j,k))

theorem apply_entry (w : SmallCol → K) (i : Fin 4) :
    p.matrix.mulVec w i=p.coord i (∑ j, p.assemble w j*p.residual j) := by
  rw [Matrix.mulVec_apply_eq_sum,Fintype.sum_prod_type,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact (p.scalar_entry i (fun k => w (j,k)) (p.residual j)).symm

theorem four_by_twenty :
    (1:p.Second) ∈ p.smallIdeal ↔ ∃ w : SmallCol → K, p.matrix.mulVec w=p.target := by
  rw [smallIdeal,Ideal.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨z,hz⟩
    let w : SmallCol → K := fun j => p.coord j.2 (z j.1)
    have hw : p.assemble w=z := by
      funext i
      rfl
    refine ⟨w,?_⟩
    funext i
    rw [apply_entry,hw,hz]
    rfl
  · rintro ⟨w,hw⟩
    refine ⟨p.assemble w,p.coords_injective _ _ ?_⟩
    intro i
    rw [←apply_entry,hw]
    rfl

namespace Universal

abbrev Params := MvPolynomial (Fin 6) (ZMod 31)

def vars : Seed Params :=
  ⟨MvPolynomial.X 0,MvPolynomial.X 1,MvPolynomial.X 2,MvPolynomial.X 3,
    MvPolynomial.X 4,MvPolynomial.X 5⟩

def guards : Ideal Params :=
  Ideal.span {vars.square*vars.qi-1,vars.det*vars.di-1}

abbrev Coeff := Params ⧸ guards
abbrev π : Params →+* Coeff := Ideal.Quotient.mk guards
def data : Seed Coeff := vars.transform π

theorem validQ : data.square*data.qi=1 := by
  unfold data
  rw [transform_square]
  change π vars.square*π vars.qi=1
  rw [←map_mul]
  change Ideal.Quotient.mk guards (vars.square*vars.qi)=1
  rw [Ideal.Quotient.mk_eq_one_iff_sub_mem,guards]
  exact Ideal.subset_span (by simp)

theorem validD : data.det*data.di=1 := by
  unfold data
  rw [transform_det]
  change π vars.det*π vars.di=1
  rw [←map_mul]
  change Ideal.Quotient.mk guards (vars.det*vars.di)=1
  rw [Ideal.Quotient.mk_eq_one_iff_sub_mem,guards]
  exact Ideal.subset_span (by simp)

variable {F : Type} [Field F] [Algebra (ZMod 31) F] [CharP F 31]

def valuesAt (v : Fin 5 → F) : Fin 6 → F :=
  ![v 0-15*v 1,v 2,v 3,v 4,((v 1)^2)⁻¹,(D (fromFive v))⁻¹]

theorem point (v : Fin 5 → F) (h : FiveTest v) :
    ∃ ρ : Coeff →+* F, data.frames ρ v := by
  let u := valuesAt v
  let φ : Params →+* F := (MvPolynomial.aeval (R:=ZMod 31) u).toRingHom
  have hφ (i : Fin 6) : φ (MvPolynomial.X i)=u i :=
    MvPolynomial.aeval_X (R:=ZMod 31) u i
  have fr : vars.frames φ v := by
    simp only [frames,vars,hφ]
    exact ⟨sub_add_cancel _ _,rfl,rfl,rfl⟩
  obtain ⟨hx,hd,he,_⟩ := h
  have g : guards ≤ RingHom.ker φ := by
    simp only [guards,Ideal.span_le,Set.insert_subset_iff,Set.singleton_subset_iff,
      SetLike.mem_coe,RingHom.mem_ker,map_sub,map_mul,map_one,sub_eq_zero]
    rw [←vars.frame_square φ v fr he,vars.frame_det φ v fr]
    have hq : φ vars.qi=((v 1)^2)⁻¹ := hφ 4
    have hr : φ vars.di=(D (fromFive v))⁻¹ := hφ 5
    rw [hq,hr]
    exact ⟨mul_inv_cancel₀ (pow_ne_zero 2 (show v 1≠0 from hx)),mul_inv_cancel₀ hd⟩
  let ρ := Ideal.Quotient.lift guards φ (fun a ha => g ha)
  exact ⟨ρ,fr⟩

def solve : Prop := ∃ w : SmallCol → Coeff, data.matrix.mulVec w=data.target

theorem necessity (h : (1:Poly) ∈ ideal) : solve :=
  data.four_by_twenty.mp (data.small_unit h validQ validD)

theorem open_empty (h : solve) : ¬∃ v : Fin 5 → F, FiveTest v := by
  rintro ⟨v,hv⟩
  obtain ⟨ρ,hr⟩ := point v hv
  exact data.from_five validQ validD ρ v hr hv (data.four_by_twenty.mpr h)

theorem small_criterion :
    (1:Poly) ∈ ideal ↔
      (1:Poly) ∈ Slice.Base.branch Slice.Base.axisWord ∧
      (1:Poly) ∈ Slice.Base.branch Slice.Base.singWord ∧ solve := by
  let : Fact (Nat.Prime 31) := ⟨by decide⟩
  let L := AlgebraicClosure (ZMod 31)
  let : CharP L 31 := charP_of_injective_algebraMap (algebraMap (ZMod 31) L).injective 31
  constructor
  · intro h
    obtain ⟨a,b,_⟩ := Slice.Base.joint_criterion.mp h
    exact ⟨a,b,necessity h⟩
  · rintro ⟨ha,hb,hs⟩
    rw [Slice.Base.branch_iff L] at ha hb
    simp only [Slice.Base.axis_value] at ha
    simp only [Slice.Base.singular_value] at hb
    change (1:Poly) ∈ Ideal.span (Reduction.generators 31 10 2502 orig)
    rw [Reduction.geometric_unit L 31 10 2502 orig]
    rintro ⟨z,hz⟩
    have hx : z 1≠0 := fun e => ha ⟨z,hz,e⟩
    have hd : D z≠0 := fun e => hb ⟨z,hz,e⟩
    exact open_empty (F:=L) hs (open_equivalence.mp ⟨z,hz,hx,hd⟩)

#print axioms validQ
#print axioms validD
#print axioms point
#print axioms necessity
#print axioms open_empty
#print axioms small_criterion
end Universal
#print axioms from_quotient
#print axioms small_unit
#print axioms recover_first
#print axioms from_five
#print axioms four_by_twenty
end
end MultiplicationBudget.BReflection.TransferWide.System019.Cut.Seed
