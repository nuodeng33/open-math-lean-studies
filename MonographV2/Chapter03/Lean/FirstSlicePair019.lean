import FirstSliceMatrix019
import FirstSliceSmith019
import Mathlib.Algebra.Polynomial.Eval.Coeff

/-! In the nonzero-f chart fix x,f. Regard d as the coefficient
indeterminate and h as the outer indeterminate. Only constants are
inverted. Hence all entries of the elimination matrix specialize at
every d, even when D drops degree or vanishes identically. -/
namespace MultiplicationBudget.BReflection.TransferWide.System019.Cut.Slice
noncomputable section
open scoped Polynomial
set_option maxHeartbeats 3400000
set_option maxRecDepth 30000
namespace OverD
variable {K : Type} [Field K]

abbrev both (K : Type) [Field K] := Polynomial (Polynomial K)
def cc (z : K) : both K := Polynomial.C (Polynomial.C z)
def Y : both K := Polynomial.C Polynomial.X
def atD (d : K) : both K →+* K[X] := Polynomial.mapRingHom (ev d)

theorem at_cc (d z : K) : atD d (cc z)=Polynomial.C z := by
  change (Polynomial.C (Polynomial.C z)).map (ev d)=_
  rw [Polynomial.map_C,ev_const]

theorem at_Y (d : K) : atD d Y=Polynomial.C d := by
  change (Polynomial.C Polynomial.X).map (ev d)=_
  rw [Polynomial.map_C,ev_var]

theorem at_X (d : K) : atD d Polynomial.X=Polynomial.X := Polynomial.map_X _

theorem at_coeff (d : K) (P : both K) (n : ℕ) :
    ev d (P.coeff n)=(atD d P).coeff n := by
  change _=(P.map (ev d)).coeff n
  rw [Polynomial.coeff_map]

theorem key (d : K) (s : ℕ → both K) :
    ∀ n j k, atD d (evalMKey s n j k) = evalMKey (atD d ∘ s) n j k
  | 0,_,_ => map_one _
  | n+1,j,k => by
    rw [evalMKey,evalMKey,map_mul,map_pow,key d s n (j+1) (k/32)]
    rfl

theorem poly (d : K) (s : ℕ → both K) (n : ℕ) :
    ∀ p : Terms, atD d (evalSPoly n s p) = evalSPoly n (atD d ∘ s) p
  | [] => map_zero _
  | (k,c)::p => by
    rw [evalSPoly,evalSPoly,map_add,map_mul,map_natCast,key,poly d s n p]

def weighted (δ : both K) (s : ℕ → both K) : Terms → both K
  | [] => 0
  | (k,c)::p =>
      (δ ^ (3-cost 10 0 k)) * ((c:both K)*evalMKey s 10 0 k) + weighted δ s p

theorem at_weighted (d : K) (δ : both K) (s : ℕ → both K) :
    ∀ p, atD d (weighted δ s p)=homogenize (atD d δ) (atD d ∘ s) p
  | [] => map_zero _
  | (k,c)::p => by
    rw [weighted,homogenize,map_add,map_mul,map_pow,map_mul,map_natCast,key,at_weighted d δ s p]

variable (x f : K)

def H : both K := 22*Y+11*cc x+25
def R : both K := 4*Y^2+4*Y*cc x+14*Y+11*(cc x)^2+7*cc x+12
def V : both K := -(H x*Polynomial.X+R x)*cc ((11*f)⁻¹)

variable (d : K)

theorem at_H : atD d (H x)=Polynomial.C (coeffH d x) := by
  simp only [H,coeffH,map_add,map_mul,map_ofNat,at_Y,at_cc]

theorem at_R : atD d (R x)=Polynomial.C (restE d x) := by
  simp only [R,restE,map_add,map_mul,map_pow,map_ofNat,at_Y,at_cc]

theorem at_V : atD d (V x f)=(primary d x f).v := by
  rw [V,map_mul,map_neg,map_add,map_mul,at_H,at_R,at_cc,at_X]
  rfl

def inputs : ℕ → both K
  | 0 => Y
  | 1 => cc x
  | 2 => cc f
  | 3 => Polynomial.X
  | 4 => V x f
  | _ => 0

theorem at_inputs : atD d ∘ inputs x f=(primary d x f).base := by
  funext j
  by_cases h : 5≤j
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_comm]
    exact map_zero _
  interval_cases j
  · exact at_Y d
  · exact at_cc d x
  · exact at_cc d f
  · exact at_X d
  · exact at_V x f d

def Δ : both K := 11*Polynomial.X+4*Y+8*cc f+8*V x f+2*cc x+7
def G : both K := 7*(11*Polynomial.X+4*Y+11*cc x+7)
def startP (i : ℕ) := evalSPoly 5 (inputs x f) (baseTerms i)
def PU := -(startP x f 3+5*(startP x f 1+startP x f 2))
def PS := (startP x f 1*Δ x f+cc f*PU x f)*cc (x⁻¹)
def PR := (startP x f 2*Δ x f+V x f*PU x f)*cc (x⁻¹)
def PC := (startP x f 4*(Δ x f)^2-4*cc x*PS x f*Δ x f+2*PS x f*PR x f)*
  cc ((9*x)⁻¹)

theorem at_Δ : atD d (Δ x f)=(primary d x f).den := by
  simp only [Δ,map_add,map_mul,map_ofNat,at_X,at_Y,at_cc,at_V]
  rfl

theorem at_G : atD d (G x)=(primary d x f).grad := by
  simp only [G,map_add,map_mul,map_ofNat,at_X,at_Y,at_cc]
  rfl

theorem at_startP (i : ℕ) : atD d (startP x f i)=(primary d x f).starter i := by
  rw [startP,poly,at_inputs]
  rfl

theorem at_PU : atD d (PU x f)=(primary d x f).nu := by
  simp only [PU,map_add,map_mul,map_neg,map_ofNat,at_startP]
  rfl

theorem at_PS : atD d (PS x f)=(primary d x f).ns := by
  simp only [PS,map_add,map_mul,at_cc,at_startP,at_Δ,at_PU]
  rfl

theorem at_PR : atD d (PR x f)=(primary d x f).nr := by
  simp only [PR,map_add,map_mul,at_cc,at_startP,at_Δ,at_PU,at_V]
  rfl

theorem at_PC : atD d (PC x f)=(primary d x f).nc := by
  simp only [PC,map_add,map_mul,map_sub,map_pow,map_ofNat,at_cc,at_startP,at_Δ,at_PS,at_PR]
  rfl

def lift (t : K) : ℕ → both K
  | 5 => PU x f
  | 6 => cc t
  | 7 => PS x f
  | 8 => PR x f
  | 9 => PC x f+(Δ x f)^2*G x*cc t
  | j => inputs x f j

theorem at_lift (t : K) : atD d ∘ lift x f t=(primary d x f).lifted t := by
  funext j
  by_cases h : 10≤j
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_comm]
    exact map_zero _
  interval_cases j
  · exact congrFun (at_inputs x f d) 0
  · exact congrFun (at_inputs x f d) 1
  · exact congrFun (at_inputs x f d) 2
  · exact congrFun (at_inputs x f d) 3
  · exact congrFun (at_inputs x f d) 4
  · exact at_PU x f d
  · exact at_cc d t
  · exact at_PS x f d
  · exact at_PR x f d
  · simp only [Function.comp_apply,lift,map_add,map_mul,map_pow,at_PC,at_Δ,at_G x f d,at_cc]
    rfl

def Q (i : Fin 3) (t : K) := weighted (Δ x f) (lift x f t) (raw (5+i.val))
def Z (i : Fin 3) (t : K) := weighted (Δ x f) (lift x f t) (raw (8+i.val))
def W₀ := (Δ x f)^3
def Qw : Fin 3 → both K := ![cc f,V x f,Δ x f]
def Cw (i : Fin 3) : both K := cc (weightC i)

theorem at_Q (i : Fin 3) (t : K) : atD d (Q x f i t)=(primary d x f).quad i t := by
  rw [Q,at_weighted,at_Δ,at_lift]
  rfl

theorem at_Z (i : Fin 3) (t : K) : atD d (Z x f i t)=(primary d x f).cube i t := by
  rw [Z,at_weighted,at_Δ,at_lift]
  rfl

theorem at_W₀ : atD d (W₀ x f)=(primary d x f).W := by
  rw [W₀,map_pow,at_Δ]
  rfl

theorem at_Qw (i : Fin 3) : atD d (Qw x f i)=(primary d x f).qw i := by
  fin_cases i
  · exact at_cc d f
  · exact at_V x f d
  · exact at_Δ x f d

theorem at_Cw (i : Fin 3) : atD d (Cw i)=cw i := at_cc d _

def Lq (i : Fin 3) := Q x f i 1-Q x f i 0+W₀ x f*Qw x f i
def Sq (i : Fin 3) := 16*(Z x f i 1+Z x f i (-1)-2*Z x f i 0)
def Lc (i : Fin 3) := Z x f i 1-Z x f i 0-Sq x f i-W₀ x f*Cw i

theorem at_Lq (i : Fin 3) : atD d (Lq x f i)=(primary d x f).lq i := by
  simp only [Lq,map_add,map_sub,map_mul,at_Q,at_W₀,at_Qw]
  rfl

theorem at_Sq (i : Fin 3) : atD d (Sq x f i)=(primary d x f).sq i := by
  simp only [Sq,map_add,map_sub,map_mul,map_ofNat,at_Z]
  rfl

theorem at_Lc (i : Fin 3) : atD d (Lc x f i)=(primary d x f).lc i := by
  simp only [Lc,map_sub,map_mul,at_Z,at_Sq,at_W₀,at_Cw]
  rfl

def Vec : Slot → both K × both K
  | .inl i =>
      (Δ x f*Lq x f i-Qw x f i*Lq x f 2,Δ x f*Q x f i 0-Qw x f i*Q x f 2 0)
  | .inr i =>
      (W₀ x f*(Δ x f)^2*Lc x f i+Δ x f*Sq x f i*Lq x f 2+
        Cw i*((Lq x f 2)^2+W₀ x f*Δ x f*Q x f 2 0),
       W₀ x f*(Δ x f)^2*Z x f i 0+Δ x f*Sq x f i*Q x f 2 0+
        Cw i*Lq x f 2*Q x f 2 0)

theorem at_Vec (i : Slot) :
    atD d (Vec x f i).1=((primary d x f).vector i).1 ∧
    atD d (Vec x f i).2=((primary d x f).vector i).2 := by
  cases i with
  | inl i =>
    simp only [Vec,map_mul,map_sub,at_Δ,at_Lq,at_Qw,at_Q]
    exact ⟨rfl,rfl⟩
  | inr i =>
    simp only [Vec,map_mul,map_add,map_pow,at_Δ,at_W₀,at_Lq,at_Lc,at_Sq,at_Cw,at_Q,at_Z]
    exact ⟨rfl,rfl⟩

def checks : TestIndex → both K
  | .inl (i,j) => (Vec x f i).1*(Vec x f j).2-(Vec x f i).2*(Vec x f j).1
  | .inr i => W₀ x f*Δ x f*(Vec x f i).2^2-
      (-Lq x f 2*(Vec x f i).2*(Vec x f i).1+Q x f 2 0*(Vec x f i).1^2)

theorem at_checks (i : TestIndex) :
    atD d (checks x f i)=(primary d x f).testPoly i := by
  cases i with
  | inl ij =>
    obtain ⟨i,j⟩ := ij
    simp only [checks,map_sub,map_mul,(at_Vec x f d i).1,(at_Vec x f d i).2,
      (at_Vec x f d j).1,(at_Vec x f d j).2]
    rfl
  | inr i =>
    simp only [checks,map_sub,map_mul,map_pow,map_add,map_neg,(at_Vec x f d i).1,
      (at_Vec x f d i).2,at_W₀,at_Δ,at_Q,at_Lq]
    rfl

def system : Matrix Row Col K[X] := Matrix.of fun i j =>
  (Polynomial.X^j.2.val*checks x f (testIdx j.1)).coeff i.val

def rhs (i : Row) := ((Δ x f)^59).coeff i.val

theorem at_system : (system x f).map (ev d)=(primary d x f).matrix := by
  ext i j
  change ev d ((Polynomial.X^j.2.val*checks x f (testIdx j.1)).coeff i.val)=_
  rw [at_coeff,map_mul,map_pow,at_X,at_checks]
  rfl

theorem at_rhs : ev d ∘ rhs x f=(primary d x f).target := by
  funext i
  rw [Function.comp_apply,rhs,at_coeff,map_pow,at_Δ]
  rfl

def allExcluded := Smith.diagonalTest (rhs x f) (system x f)

variable [IsAlgClosed K]

theorem all_d_iff :
    (∀ d, (primary d x f).excluded) ↔ allExcluded x f := by
  rw [allExcluded,←Smith.criterion]
  exact forall_congr' (fun d => by
    rw [at_system,at_rhs]
    exact (primary d x f).linear_system (primary_linear _ _ _))

theorem exists_d_iff :
    (∃ d, (primary d x f).passes) ↔ x≠0 ∧ ¬allExcluded x f := by
  rw [←all_d_iff]
  constructor
  · rintro ⟨d,hx,h⟩
    exact ⟨hx,fun g => h (g d)⟩
  · rintro ⟨hx,h⟩
    obtain ⟨d,hd⟩ := not_forall.mp h
    exact ⟨d,hx,hd⟩

theorem primary_pair :
    (∃ d x f : K, f≠0 ∧ (primary d x f).passes) ↔
    (∃ x f : K, f≠0 ∧ x≠0 ∧ ¬allExcluded x f) := by
  constructor
  · rintro ⟨d,x,f,hf,h⟩
    exact ⟨x,f,hf,(exists_d_iff x f).mp ⟨d,h⟩⟩
  · rintro ⟨x,f,hf,h⟩
    obtain ⟨d,hd⟩ := (exists_d_iff x f).mpr h
    exact ⟨d,x,f,hf,hd⟩

theorem open_pairs [CharP K 31] :
    (∃ z : ℕ → K, equations z ∧ z 1≠0 ∧ D z≠0) ↔
      (∃ x f : K, f≠0 ∧ x≠0 ∧ ¬allExcluded x f) ∨
      (∃ d x : K, coeffH d x≠0 ∧ (secondary d x).passes) ∨
      (∃ x h : K, x^2=3 ∧ (exceptional x h).passes) := by
  rw [open_three_criterion,ThreeOrFewer,primary_pair]

#print axioms at_checks
#print axioms at_system
#print axioms at_rhs
#print axioms all_d_iff
#print axioms exists_d_iff
#print axioms primary_pair
#print axioms open_pairs
end OverD
end
end MultiplicationBudget.BReflection.TransferWide.System019.Cut.Slice
