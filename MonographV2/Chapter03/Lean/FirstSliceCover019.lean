import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Choose
import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Ideal.Quotient.Operations
import FirstSliceMatrix019
import Mathlib.Algebra.Polynomial.Eval.Coeff

/-! Finite witnesses that a polynomial linear system is consistent
under every field specialization annihilating an ideal. A split uses a
known zero product. A pivot solves the system off one hypersurface,
then recurses on that hypersurface. Completeness uses a maximal ideal
among the counterexamples and clears finitely many denominators. -/
namespace MultiplicationBudget.BReflection.TransferWide.System019.Cut.Slice
noncomputable section
set_option maxHeartbeats 2500000
namespace Patch
variable {R : Type} [CommRing R] {I J : Type} [Fintype J]
variable (A : Matrix I J R) (t : I → R)

def extend (P : Ideal R) (q : R) := P ⊔ Ideal.span {q}

inductive Cover : Ideal R → Prop
  | stop (P) (unit : (1:R) ∈ P) : Cover P
  | split (P) (a b : R) (product : a*b ∈ P)
      (left : Cover (extend P a)) (right : Cover (extend P b)) : Cover P
  | solve (P) (q : R) (v : J → R)
      (hv : ∀ i, A.mulVec v i-q*t i ∈ P)
      (child : Cover (extend P q)) : Cover P

def AllPoints (P : Ideal R) : Prop :=
  ∀ (F : Type) [Field F] (φ : R →+* F), P ≤ RingHom.ker φ →
    ∃ v : J → F, (A.map φ).mulVec v=φ ∘ t

theorem sound {P : Ideal R} (proof : Cover A t P) : AllPoints A t P := by
  intro F _ φ
  have hs (Q : Ideal R) (a : R) (h : Q ≤ RingHom.ker φ) (ha : φ a=0) :
      extend Q a ≤ RingHom.ker φ :=
    sup_le h ((Ideal.span_singleton_le_iff_mem _).mpr ha)
  induction proof with
  | stop Q unit =>
    intro h
    have h₁ : φ 1=0 := h unit
    exact (one_ne_zero ((map_one φ).symm.trans h₁)).elim
  | split Q a b product _ _ left right =>
    intro h
    have h₀ : φ (a*b)=0 := h product
    rw [map_mul,mul_eq_zero] at h₀
    exact h₀.elim (fun ha => left (hs _ _ h ha)) (fun hb => right (hs _ _ h hb))
  | solve Q q v hv _ smaller =>
    intro h
    by_cases hq : φ q=0
    · exact smaller (hs _ _ h hq)
    refine ⟨(φ q)⁻¹ • (φ ∘ v),?_⟩
    rw [Matrix.mulVec_smul]
    funext i
    have he : φ (A.mulVec v i-q*t i)=0 := h (hv i)
    rw [map_sub,map_mul,sub_eq_zero] at he
    rw [Pi.smul_apply,smul_eq_mul,←RingHom.map_mulVec,he]
    exact inv_mul_cancel_left₀ hq _

theorem generic_solution (P : Ideal R) [P.IsPrime] (h : AllPoints A t P) :
    ∃ (q : R) (v : J → R), q ∉ P ∧ ∀ i, A.mulVec v i-q*t i ∈ P := by
  let B := R ⧸ P
  let F := FractionRing B
  let π : R →+* B := Ideal.Quotient.mk P
  let ι : B →+* F := algebraMap B F
  let φ := ι.comp π
  have injective : Function.Injective ι := IsFractionRing.injective B F
  have ker (a : R) : φ a=0 ↔ a ∈ P := by
    change ι (π a)=0 ↔ _
    rw [←map_zero ι, injective.eq_iff]
    exact Ideal.Quotient.eq_zero_iff_mem
  obtain ⟨u,hu⟩ := h F φ (fun a ha => (ker a).mpr ha)
  obtain ⟨c,hc⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors B) u
  obtain ⟨q,hq⟩ := Ideal.Quotient.mk_surjective (I:=P) c.val
  have hq' : π q=c.val := hq
  have hq₀ : q ∉ P := by
    intro hq₁
    have hz : π q=0 := Ideal.Quotient.eq_zero_iff_mem.mpr hq₁
    exact nonZeroDivisors.ne_zero c.property (hq'.symm.trans hz)
  have lift (j : J) : ∃ v : R, φ v=φ q*u j := by
    obtain ⟨r,hr⟩ := hc j
    obtain ⟨v,hv⟩ := Ideal.Quotient.mk_surjective (I:=P) r
    refine ⟨v,?_⟩
    change ι (π v)=ι (π q)*u j
    rw [hq',show π v=r from hv,← Algebra.smul_def]
    exact hr
  choose v hv using lift
  have hv' : φ ∘ v=φ q • u := funext hv
  refine ⟨q,v,hq₀,?_⟩
  intro i
  rw [← ker,map_sub,RingHom.map_mulVec,hv',Matrix.mulVec_smul,hu,
    Pi.smul_apply,smul_eq_mul,Function.comp_apply,map_mul,sub_self]

theorem complete [H : IsNoetherianRing R] {P : Ideal R}
    (h : AllPoints A t P) : Cover A t P := by
  classical
  by_contra bad
  obtain ⟨Q,⟨hp,hbad⟩,hm⟩ :=
    set_has_maximal_iff_noetherian.mpr H
      {Q | P ≤ Q ∧ ¬ Cover A t Q} ⟨P,le_rfl,bad⟩
  have enlarge (a : R) (ha : a ∉ Q) : Cover A t (extend Q a) := by
    by_contra h₁
    have hle : Q ≤ extend Q a := le_sup_left
    apply hm _ ⟨hp.trans hle,h₁⟩
    refine lt_iff_le_not_ge.mpr ⟨hle,?_⟩
    intro hn
    exact ha ((Ideal.span_singleton_le_iff_mem Q).mp (le_trans le_sup_right hn))
  have proper : Q ≠ ⊤ := by
    intro hQ
    apply hbad
    exact Cover.stop _ (by rw [hQ]; exact Submodule.mem_top)
  have prime : Ideal.IsPrime Q := by
    refine ⟨proper,?_⟩
    intro a b hab
    by_cases ha : a ∈ Q
    · exact Or.inl ha
    by_cases hb : b ∈ Q
    · exact Or.inr hb
    exact (hbad (Cover.split Q a b hab (enlarge a ha) (enlarge b hb))).elim
  let : Ideal.IsPrime Q := prime
  have hQ : AllPoints A t Q := fun F _ φ hf => h F φ (hp.trans hf)
  obtain ⟨q,v,hq,hv⟩ := generic_solution A t Q hQ
  exact hbad (Cover.solve Q q v hv (enlarge q hq))

theorem criterion [IsNoetherianRing R] (P : Ideal R) :
    Cover A t P ↔ AllPoints A t P := ⟨sound A t,complete A t⟩

#print axioms sound
#print axioms generic_solution
#print axioms complete
#print axioms criterion
end Patch
end
end MultiplicationBudget.BReflection.TransferWide.System019.Cut.Slice

/-! The three coordinates and the three scalar inverses in the
nonzero chart may be treated as formal elements of any commutative
ring. Over that ring the coefficient matrix and the target contain
only sums, products and coefficient projections. -/
namespace MultiplicationBudget.BReflection.TransferWide.System019.Cut.Slice
noncomputable section
open scoped Polynomial
set_option maxHeartbeats 3300000
set_option maxRecDepth 30000
namespace Formal

structure Data (T : Type) where
  d : T
  x : T
  f : T
  xi : T
  ix : T
  jf : T

variable {T : Type} [CommRing T] {K : Type} [Field K]

structure Point (a : Data T) (K : Type) [Field K] where
  φ : T →+* K
  hx : φ a.xi=(φ a.x)⁻¹
  hi : φ a.ix=(9*φ a.x)⁻¹
  hj : φ a.jf=(11*φ a.f)⁻¹

variable {a : Data T} (p : Point a K)

def spec : T[X] →+* K[X] := Polynomial.mapRingHom p.φ
def image : Slice K := primary (p.φ a.d) (p.φ a.x) (p.φ a.f)
abbrev cc (t : T) : T[X] := Polynomial.C t

theorem at_cc (z : T) : spec p (cc z)=Polynomial.C (p.φ z) := Polynomial.map_C _
theorem at_X : spec p Polynomial.X=Polynomial.X := Polynomial.map_X _
theorem at_coeff (P : T[X]) (n : ℕ) :
    p.φ (P.coeff n)=(spec p P).coeff n := by
  change _=(P.map p.φ).coeff n
  rw [Polynomial.coeff_map]

theorem key (s : ℕ → T[X]) :
    ∀ n j k, spec p (evalMKey s n j k) = evalMKey (spec p ∘ s) n j k
  | 0,_,_ => map_one _
  | n+1,j,k => by
    rw [evalMKey,evalMKey,map_mul,map_pow,key s n (j+1) (k/32)]
    rfl

theorem poly (s : ℕ → T[X]) (n : ℕ) :
    ∀ q : Terms, spec p (evalSPoly n s q) = evalSPoly n (spec p ∘ s) q
  | [] => map_zero _
  | (k,c)::q => by
    rw [evalSPoly,evalSPoly,map_add,map_mul,map_natCast,key,poly s n q]

def weighted (δ : T[X]) (s : ℕ → T[X]) : Terms → T[X]
  | [] => 0
  | (k,c)::q =>
      (δ ^ (3-cost 10 0 k)) * ((c:T[X])*evalMKey s 10 0 k) + weighted δ s q

theorem at_weighted (δ : T[X]) (s : ℕ → T[X]) :
    ∀ q, spec p (weighted δ s q)=homogenize (spec p δ) (spec p ∘ s) q
  | [] => map_zero _
  | (k,c)::q => by
    rw [weighted,homogenize,map_add,map_mul,map_pow,map_mul,map_natCast,key,at_weighted δ s q]

section
variable (z : Data T)

def H := 22*cc z.d+11*cc z.x+25
def R := 4*(cc z.d)^2+4*cc z.d*cc z.x+14*cc z.d+11*(cc z.x)^2+7*cc z.x+12
def V := -(H z*Polynomial.X+R z)*cc z.jf

def inputs : ℕ → T[X]
  | 0 => cc z.d
  | 1 => cc z.x
  | 2 => cc z.f
  | 3 => Polynomial.X
  | 4 => V z
  | _ => 0

def Δ := 11*Polynomial.X+4*cc z.d+8*cc z.f+8*V z+2*cc z.x+7
def G := 7*(11*Polynomial.X+4*cc z.d+11*cc z.x+7)
def startP (i : ℕ) := evalSPoly 5 (inputs z) (baseTerms i)
def PU := -(startP z 3+5*(startP z 1+startP z 2))
def PS := (startP z 1*Δ z+cc z.f*PU z)*cc z.xi
def PR := (startP z 2*Δ z+V z*PU z)*cc z.xi
def PC := (startP z 4*(Δ z)^2-4*cc z.x*PS z*Δ z+2*PS z*PR z)*cc z.ix

def lift (t : T) : ℕ → T[X]
  | 5 => PU z
  | 6 => cc t
  | 7 => PS z
  | 8 => PR z
  | 9 => PC z+(Δ z)^2*G z*cc t
  | j => inputs z j

def Q (i : Fin 3) (t : T) := weighted (Δ z) (lift z t) (raw (5+i.val))
def Z (i : Fin 3) (t : T) := weighted (Δ z) (lift z t) (raw (8+i.val))
def W₀ := (Δ z)^3
def Qw : Fin 3 → T[X] := ![cc z.f,V z,Δ z]
def Cw : Fin 3 → T[X] := ![-8,-8,9]
def Lq (i : Fin 3) := Q z i 1-Q z i 0+W₀ z*Qw z i
def Sq (i : Fin 3) := 16*(Z z i 1+Z z i (-1)-2*Z z i 0)
def Lc (i : Fin 3) := Z z i 1-Z z i 0-Sq z i-W₀ z*Cw i

def Vec : Slot → T[X] × T[X]
  | .inl i =>
      (Δ z*Lq z i-Qw z i*Lq z 2,Δ z*Q z i 0-Qw z i*Q z 2 0)
  | .inr i =>
      (W₀ z*(Δ z)^2*Lc z i+Δ z*Sq z i*Lq z 2+
        Cw i*((Lq z 2)^2+W₀ z*Δ z*Q z 2 0),
       W₀ z*(Δ z)^2*Z z i 0+Δ z*Sq z i*Q z 2 0+
        Cw i*Lq z 2*Q z 2 0)

def checks : TestIndex → T[X]
  | .inl (i,j) => (Vec z i).1*(Vec z j).2-(Vec z i).2*(Vec z j).1
  | .inr i => W₀ z*Δ z*(Vec z i).2^2-
      (-Lq z 2*(Vec z i).2*(Vec z i).1+Q z 2 0*(Vec z i).1^2)

def system : Matrix Row Col T := Matrix.of fun i j =>
  (Polynomial.X^j.2.val*checks z (testIdx j.1)).coeff i.val

def rhs (i : Row) := ((Δ z)^59).coeff i.val
end

theorem at_H : spec p (H a)=Polynomial.C (coeffH (p.φ a.d) (p.φ a.x)) := by
  simp only [H,coeffH,map_add,map_mul,map_ofNat,at_cc]

theorem at_R : spec p (R a)=Polynomial.C (restE (p.φ a.d) (p.φ a.x)) := by
  simp only [R,restE,map_add,map_mul,map_pow,map_ofNat,at_cc]

theorem at_V : spec p (V a)=(image p).v := by
  rw [V,map_mul,map_neg,map_add,map_mul,at_H,at_R,at_cc,at_X,p.hj]
  rfl

theorem at_inputs : spec p ∘ inputs a=(image p).base := by
  funext j
  by_cases h : 5≤j
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_comm]
    exact map_zero _
  interval_cases j
  · exact at_cc p _
  · exact at_cc p _
  · exact at_cc p _
  · exact at_X p
  · exact at_V p

theorem at_Δ : spec p (Δ a)=(image p).den := by
  simp only [Δ,map_add,map_mul,map_ofNat,at_X,at_cc,at_V]
  rfl

theorem at_G : spec p (G a)=(image p).grad := by
  simp only [G,map_add,map_mul,map_ofNat,at_X,at_cc]
  rfl

theorem at_startP (i : ℕ) : spec p (startP a i)=(image p).starter i := by
  rw [startP,poly,at_inputs]
  rfl

theorem at_PU : spec p (PU a)=(image p).nu := by
  simp only [PU,map_add,map_mul,map_neg,map_ofNat,at_startP]
  rfl

theorem at_PS : spec p (PS a)=(image p).ns := by
  simp only [PS,map_add,map_mul,at_cc,at_startP,at_Δ,at_PU,p.hx]
  rfl

theorem at_PR : spec p (PR a)=(image p).nr := by
  simp only [PR,map_add,map_mul,at_cc,at_startP,at_Δ,at_PU,at_V,p.hx]
  rfl

theorem at_PC : spec p (PC a)=(image p).nc := by
  simp only [PC,map_add,map_mul,map_sub,map_pow,map_ofNat,at_cc,at_startP,at_Δ,at_PS,at_PR,p.hi]
  rfl

theorem at_lift (t : T) : spec p ∘ lift a t=(image p).lifted (p.φ t) := by
  funext j
  by_cases h : 10≤j
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_comm]
    exact map_zero _
  interval_cases j
  · exact congrFun (at_inputs p) 0
  · exact congrFun (at_inputs p) 1
  · exact congrFun (at_inputs p) 2
  · exact congrFun (at_inputs p) 3
  · exact congrFun (at_inputs p) 4
  · exact at_PU p
  · exact at_cc p _
  · exact at_PS p
  · exact at_PR p
  · simp only [Function.comp_apply,lift,map_add,map_mul,map_pow,at_PC,at_Δ,at_G,at_cc]
    rfl

theorem at_Q (i : Fin 3) (t : T) : spec p (Q a i t)=(image p).quad i (p.φ t) := by
  rw [Q,at_weighted,at_Δ,at_lift]
  rfl

theorem at_Z (i : Fin 3) (t : T) : spec p (Z a i t)=(image p).cube i (p.φ t) := by
  rw [Z,at_weighted,at_Δ,at_lift]
  rfl

theorem at_W₀ : spec p (W₀ a)=(image p).W := by
  rw [W₀,map_pow,at_Δ]
  rfl

theorem at_Qw (i : Fin 3) : spec p (Qw a i)=(image p).qw i := by
  fin_cases i
  · exact at_cc p _
  · exact at_V p
  · exact at_Δ p

theorem at_Cw (i : Fin 3) : spec p (Cw i)=cw i := by
  fin_cases i <;> simp [Cw,cw,weightC,map_ofNat]

theorem at_Lq (i : Fin 3) : spec p (Lq a i)=(image p).lq i := by
  simp only [Lq,map_add,map_sub,map_mul,at_Q,at_W₀,at_Qw,map_one,map_zero]
  rfl

theorem at_Sq (i : Fin 3) : spec p (Sq a i)=(image p).sq i := by
  simp only [Sq,map_add,map_sub,map_mul,map_ofNat,at_Z,map_one,map_zero,map_neg]
  rfl

theorem at_Lc (i : Fin 3) : spec p (Lc a i)=(image p).lc i := by
  simp only [Lc,map_sub,map_mul,at_Z,at_Sq,at_W₀,at_Cw,map_one,map_zero]
  rfl

theorem at_Vec (i : Slot) :
    spec p (Vec a i).1=((image p).vector i).1 ∧
    spec p (Vec a i).2=((image p).vector i).2 := by
  cases i with
  | inl i =>
    simp only [Vec,map_mul,map_sub,at_Δ,at_Lq,at_Qw,at_Q,map_zero]
    exact ⟨rfl,rfl⟩
  | inr i =>
    simp only [Vec,map_mul,map_add,map_pow,at_Δ,at_W₀,at_Lq,at_Lc,at_Sq,at_Cw,at_Q,at_Z,map_zero]
    exact ⟨rfl,rfl⟩

theorem at_checks (i : TestIndex) :
    spec p (checks a i)=(image p).testPoly i := by
  cases i with
  | inl ij =>
    obtain ⟨i,j⟩ := ij
    simp only [checks,map_sub,map_mul,(at_Vec p i).1,(at_Vec p i).2,
      (at_Vec p j).1,(at_Vec p j).2]
    rfl
  | inr i =>
    simp only [checks,map_sub,map_mul,map_pow,map_add,map_neg,(at_Vec p i).1,
      (at_Vec p i).2,at_W₀,at_Δ,at_Q,at_Lq,map_zero]
    rfl

theorem at_system : (system a).map p.φ=(image p).matrix := by
  ext i j
  change p.φ ((Polynomial.X^j.2.val*checks a (testIdx j.1)).coeff i.val)=_
  rw [at_coeff p,map_mul,map_pow,at_X,at_checks]
  rfl

theorem at_rhs : p.φ ∘ rhs a=(image p).target := by
  funext i
  rw [Function.comp_apply,rhs,at_coeff p,map_pow,at_Δ]
  rfl

#print axioms at_lift
#print axioms at_checks
#print axioms at_system
#print axioms at_rhs
end Formal
end
end MultiplicationBudget.BReflection.TransferWide.System019.Cut.Slice
