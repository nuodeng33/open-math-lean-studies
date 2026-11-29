import MatrixCertificates.MultiplicationFivefoldOcticGuard

/-! An exact SOS certificate format for excluding an open ball on the
fivefold-root slice. The denominator and all numerators come from the
three actual normalized wires. No existence of such a certificate is assumed. -/
namespace MultiplicationBudget.FivefoldSOS
open Polynomial Filter Topology FivefoldSlice FivefoldOcticGuard Rank32
noncomputable section

/-- The first 25 free input coordinates of the normalized wire, followed
by the three readout weights of the degree-12, penultimate, and final gates.
Readout weights 27 through 31 are all set to zero. -/
def strippedWeights {R : Type*} [CommRing R] (x : Fin 28→R) (i : Fin 35) : R :=
  if i.val=0 then x 0 else if i.val=1 then 0 else if i.val=2 then x 1 else if i.val=3 then x 3+1
  else if h : i.val<27 then x ⟨i.val-2,by omega⟩
  else if i.val<32 then 0 else x ⟨i.val-7,by omega⟩

private def extract (z : Fin 35→ℝ) (i : Fin 28) : ℝ :=
  if i.val=0 then z 0 else if i.val=1 then z 2 else if h : i.val<25 then z ⟨i.val+2,by omega⟩
  else z ⟨i.val+7,by omega⟩

private def trimFive (z : Fin 35→ℝ) (i : Fin 35) : ℝ :=
  if 27 ≤ i.val ∧ i.val<32 then 0 else z i

private theorem strip_spec (z : Fin 35→ℝ) (one : z 1=0) (unit : z 3=z 5+1) :
    strippedWeights (extract z)=trimFive z := by
  funext i
  fin_cases i <;> first | rfl | exact one.symm | exact unit.symm

private def O {R : Type*} [CommRing R] (z : Fin 35→R) : R[X] :=
  let a : R[X] := X*X
  let b := (a+C (z 0)*X)*(a+C (z 1)*X)
  (b+C (z 2)*X+C (z 3)*a)*(b+C (z 4)*X+C (z 5)*a)

private def rawZ {R : Type*} [CommRing R] (s : Shape) (x : Fin 28→R) : R[X] :=
  wire s (fun i=>C (strippedWeights x i)) X

/-- K and the stripped gates over the polynomial ring of the 28 actual variables. -/
def guard : R28 :=
  let x (i : Fin 28) : R28 := MvPolynomial.X i
  x 1*x 3+(x 3+1)*x 2-x 0*((x 3+1)*x 3+x 0*(x 1+x 2))

def Z (s : Shape) : R28[X] := rawZ s (fun i=>MvPolynomial.X i)
def octic : R28[X] := O (strippedWeights (fun i=>MvPolynomial.X i : Fin 28→R28))

/-- Numerator for the physical target coefficient of degree j+5. -/
def numerator (s : Shape) (j : Fin 28) : R28 :=
  guard*(Z s).coeff (j.val+5)+(MvPolynomial.X 0*(Z s).coeff 4-(Z s).coeff 3)*octic.coeff (j.val+5)

private theorem map_stripped {A B : Type*} [CommRing A] [CommRing B] (φ : A→+*B) (x : Fin 28→A) :
    φ ∘ strippedWeights x = strippedWeights (φ ∘ x) := by
  funext i
  dsimp only [Function.comp_apply,strippedWeights]
  split_ifs <;> simp

private theorem eval_octic (x : P28) (i : ℕ) : MvPolynomial.eval x (octic.coeff i)=
    (O (strippedWeights x)).coeff i := by
  rw [←coeff_map]
  simp only [octic,O,Polynomial.map_mul,Polynomial.map_add,map_X,map_C]
  have e (k : Fin 35) : MvPolynomial.eval x (strippedWeights (fun i=>MvPolynomial.X i : Fin 28→R28) k)=
      strippedWeights x k := by
    simpa [Function.comp_def] using (congrFun (map_stripped (MvPolynomial.eval x) (fun i=>MvPolynomial.X i)) k)
  simp only [e]

private theorem eval_Z (s : Shape) (x : P28) (i : ℕ) :
    MvPolynomial.eval x ((Z s).coeff i)=(rawZ s x).coeff i := by
  let φ := Polynomial.mapRingHom (MvPolynomial.eval x)
  have h := wire_map s φ φ.map_add φ.map_mul (fun i=>C (strippedWeights (fun j=>MvPolynomial.X j : Fin 28→R28) i)) X
  have w : φ ∘ (fun i=>C (strippedWeights (fun j=>MvPolynomial.X j : Fin 28→R28) i))=
      (fun i=>C (strippedWeights x i)) := by
    funext i
    simp only [φ,Function.comp_apply,coe_mapRingHom,map_C]
    simpa [Function.comp_def] using congrArg (C : ℝ→ℝ[X]) (congrFun
      (map_stripped (MvPolynomial.eval x) (fun j=>MvPolynomial.X j)) i)
  rw [w,show φ X=X by simp [φ]] at h
  exact (coeff_map _ _).symm.trans (congrArg (fun r : ℝ[X]=>r.coeff i) h)

open private MultiplicationBudget.FivefoldOcticGuard.low
  MultiplicationBudget.FivefoldOcticGuard.low_invariants MultiplicationBudget.FivefoldOcticGuard.trim
  MultiplicationBudget.FivefoldOcticGuard.trim_output MultiplicationBudget.FivefoldOcticGuard.rawOct
  MultiplicationBudget.FivefoldOcticGuard.polynomial_nonzero_dense
  MultiplicationBudget.FivefoldOcticGuard.pad MultiplicationBudget.FivefoldOcticGuard.high_pad
  MultiplicationBudget.FivefoldOcticGuard.pad_mem MultiplicationBudget.FivefoldOcticGuard.high_cont
  MultiplicationBudget.FivefoldOcticGuard.principal_dense_slice
  from MatrixCertificates.MultiplicationFivefoldOcticGuard

private theorem readout_diff (k d e f : ℝ) (B C₈ D E F : ℝ[X]) :
    C 0+C 0*X+C 0*(X*X)+C 0*B+C k*C₈+C d*D+C e*E+C f*F =
    (C 0+C 0*X+C 0*(X*X)+C 0*B+C 0*C₈+C d*D+C e*E+C f*F)+C k*C₈ := by
  simp only [map_zero,zero_mul,zero_add]; abel

private theorem split_readout (s : Shape) (z : Fin 35→ℝ) (one : z 1=0) (unit : z 3=z 5+1) :
    wire s (fun i=>C (z i)) X=
      rawZ s (extract z)+C (z 31)*O z+MultiplicationBudget.FivefoldOcticGuard.low z := by
  rw [MultiplicationBudget.FivefoldOcticGuard.trim_output s z one]
  congr 1
  unfold rawZ; rw [strip_spec z one unit]
  cases s <;> exact readout_diff (z 31) (z 32) (z 33) (z 34) _ (O z) _ _ _

/-- Every actual normalized fivefold witness satisfies the cleared
numerator equations. This identity also holds at K=0. -/
theorem numerator_equations (s : Shape) (z : Fin 35→ℝ) (one : z 1=0) (unit : z 3=z 5+1)
    (v : Slice) (rows : ∀ i : Fin 33, v.val i=(wire s (fun j=>C (z j)) X).coeff i) :
    ∃ x : P28, MvPolynomial.eval x guard=K z ∧
      ∀ j, MvPolynomial.eval x (numerator s j)=K z*highRows v.val j := by
  let x := extract z
  have g : MvPolynomial.eval x guard=K z := by
    simp only [guard,map_add,map_mul,map_sub,map_one,MvPolynomial.eval_X,K,unit]
    rfl
  have o : O (strippedWeights x)=O z := by rw [show strippedWeights x=trimFive z from strip_spec z one unit]; rfl
  have w (i : Fin 33) : v.val i=(rawZ s x).coeff i+z 31*(O z).coeff i+
      (MultiplicationBudget.FivefoldOcticGuard.low z).coeff i := by
    rw [rows,split_readout s z one unit,coeff_add,coeff_add,coeff_C_mul]
  have l := MultiplicationBudget.FivefoldOcticGuard.low_invariants z
  have e3 := (w 3).symm.trans (v.property.2 3 (by decide))
  have e4 := (w 4).symm.trans (v.property.2 4 (by decide))
  let L := MultiplicationBudget.FivefoldOcticGuard.low z
  change (rawZ s x).coeff 3+z 31*(O z).coeff 3+L.coeff 3=0 at e3
  change (rawZ s x).coeff 4+z 31*(O z).coeff 4+L.coeff 4=0 at e4
  have el : L.coeff 3=z 0*L.coeff 4 := l.2
  have a : K z*z 31=z 0*(rawZ s x).coeff 4-(rawZ s x).coeff 3 := by
    rw [K_is_octic_coefficient z one]
    change ((O z).coeff 3-z 0*(O z).coeff 4)*z 31=_
    linear_combination e3-z 0*e4-el
  refine ⟨x,g,?_⟩
  intro j
  have target := w ⟨j.val+5,by omega⟩
  rw [coeff_eq_zero_of_natDegree_lt (l.1.trans_lt (by omega : 4 < j.val+5)),add_zero] at target
  change highRows v.val j=(rawZ s x).coeff (j.val+5)+z 31*(O z).coeff (j.val+5) at target
  simp only [numerator,map_add,map_mul,map_sub,MvPolynomial.eval_X,g,eval_Z,eval_octic,o,target]
  change _+(z 0*(rawZ s x).coeff 4-(rawZ s x).coeff 3)*_=_
  rw [←a]; ring

/-- Squared physical distance to a center in rows 5…32, minus the requested
radius squared, multiplied by the square of the guard. -/
def gap (s : Shape) (y : P28) (ε : ℝ) : R28 :=
  (∑ j : Fin 28, (numerator s j-guard*MvPolynomial.C (y j))^2)-MvPolynomial.C (ε^2)*guard^2

/-- Finite data for one shape. All equality checks are identities of real
multivariate polynomials. The multiplier may vanish at individual inputs. -/
structure Certificate (s : Shape) (y : P28) (ε : ℝ) where
  multiplier : R28
  nonzero : multiplier≠0
  squares : List R28
  identity : multiplier^2*gap s y ε = (squares.map (fun p=>p^2)).sum

private theorem squares_nonneg (x : P28) (fs : List R28) :
    0≤MvPolynomial.eval x ((fs.map (fun p=>p^2)).sum) := by
  induction fs with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons,List.sum_cons,map_add,map_pow]
    exact add_nonneg (sq_nonneg _) ih

theorem Certificate.nonnegative {s y ε} (cert : Certificate s y ε) (x : P28) :
    0≤MvPolynomial.eval x (gap s y ε) := by
  have cl : IsClosed {u : P28 | 0≤MvPolynomial.eval u (gap s y ε)} :=
    isClosed_le continuous_const (MvPolynomial.continuous_eval _)
  have inc : {u : P28 | MvPolynomial.eval u cert.multiplier≠0} ⊆
      {u | 0≤MvPolynomial.eval u (gap s y ε)} := by
    intro u good
    have eq := congrArg (MvPolynomial.eval u) cert.identity
    rw [map_mul,map_pow] at eq
    exact nonneg_of_mul_nonneg_right (eq ▸ squares_nonneg u _) (sq_pos_of_ne_zero good)
  exact closure_minimal inc cl (MultiplicationBudget.FivefoldOcticGuard.polynomial_nonzero_dense _ cert.nonzero x)

theorem certificate_excludes {y : P28} {ε : ℝ} (cert : ∀ s : Shape, Certificate s y ε)
    (v : Slice) (hit : v∈regularSlice) : ε^2 ≤ ∑ j : Fin 28, (highRows v.val j-y j)^2 := by
  obtain ⟨s,z,one,unit,k,rows⟩ := hit
  obtain ⟨x,kg,n⟩ := numerator_equations s z one unit v rows
  have nonneg := (cert s).nonnegative x
  simp only [gap,map_sub,map_mul,map_sum,map_pow,MvPolynomial.eval_C,kg,n] at nonneg
  have eq : (∑ j : Fin 28, (K z*highRows v.val j-K z*y j)^2)-ε^2*K z^2 =
      K z^2*((∑ j : Fin 28, (highRows v.val j-y j)^2)-ε^2) := by
    rw [mul_sub,Finset.mul_sum]
    simp only [←mul_sub,mul_pow]; ring
  rw [eq] at nonneg
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right nonneg (sq_pos_of_ne_zero k))

def relBall (y : P28) (ε : ℝ) : Set Slice := {v | (∑ j : Fin 28, (highRows v.val j-y j)^2)<ε^2}

/-- A valid three-shape certificate excludes an explicitly given nonempty
relatively open ball from the regular wires and settles the negative alternative. -/
theorem dSix_eq_30_of_certificate (y : P28) (ε : ℝ) (lead : y 27≠0) (positive : 0<ε)
    (cert : ∀ s : Shape, Certificate s y ε) :
    IsOpen (relBall y ε) ∧ (relBall y ε).Nonempty ∧ Disjoint (relBall y ε) regularSlice ∧ dSix=30 := by
  have opn : IsOpen (relBall y ε) := by
    apply isOpen_lt _ continuous_const
    apply continuous_finset_sum
    intro j _
    exact ((((continuous_apply j).comp (MultiplicationBudget.FivefoldOcticGuard.high_cont.comp continuous_subtype_val)).sub continuous_const).pow 2)
  have ne : (relBall y ε).Nonempty := by
    refine ⟨⟨MultiplicationBudget.FivefoldOcticGuard.pad y,MultiplicationBudget.FivefoldOcticGuard.pad_mem y lead⟩,?_⟩
    change (∑ j : Fin 28, (highRows (MultiplicationBudget.FivefoldOcticGuard.pad y) j-y j)^2)<ε^2
    rw [MultiplicationBudget.FivefoldOcticGuard.high_pad]
    simpa using sq_pos_of_pos positive
  have dis : Disjoint (relBall y ε) regularSlice := Set.disjoint_left.mpr fun v inBall hit=>
    (not_lt_of_ge (certificate_excludes cert v hit)) inBall
  refine ⟨opn,ne,dis,?_⟩
  rcases dSix_eq_thirty_or_thirty_two with h|h
  · exact h
  · obtain ⟨v,r,b⟩ := (dSix_eq_32_iff_regular_fivefold.mp h).exists_mem_open opn ne
    exact False.elim (Set.disjoint_left.mp dis b r)

/-- Inside the certified ball there is a nonempty relatively open set
omitted even by singular chart witnesses. -/
theorem exact_subhole_of_certificate (y : P28) (ε : ℝ) (lead : y 27≠0) (positive : 0<ε)
    (cert : ∀ s : Shape, Certificate s y ε) :
    ∃ U : Set Slice, IsOpen U ∧ U.Nonempty ∧ U⊆relBall y ε ∧ Disjoint U exactSlice := by
  obtain ⟨opn,ne,dis,_⟩ := dSix_eq_30_of_certificate y ε lead positive cert
  obtain ⟨H,nz,same⟩ := regular_exact_generic
  let V : Set Slice := {v | MvPolynomial.eval (highRows v.val) H≠0}
  have openV : IsOpen V := isOpen_ne_fun ((MvPolynomial.continuous_eval H).comp
    (MultiplicationBudget.FivefoldOcticGuard.high_cont.comp continuous_subtype_val)) continuous_const
  obtain ⟨v,hv,inside⟩ := (MultiplicationBudget.FivefoldOcticGuard.principal_dense_slice H nz).exists_mem_open opn ne
  refine ⟨relBall y ε∩V,opn.inter openV,⟨v,inside,hv⟩,Set.inter_subset_left,?_⟩
  exact Set.disjoint_left.mpr fun w hw hit => Set.disjoint_left.mp dis hw.1 ((same w hw.2).mp hit)

#print axioms exact_subhole_of_certificate
#print axioms numerator_equations
#print axioms Certificate.nonnegative
#print axioms certificate_excludes
#print axioms dSix_eq_30_of_certificate
end
end MultiplicationBudget.FivefoldSOS
