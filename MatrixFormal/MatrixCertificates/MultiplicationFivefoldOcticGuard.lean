import MatrixCertificates.MultiplicationFivefoldSlice

/-! Removing the singular octic coefficient on the intrinsic fivefold slice.
After four low readout weights and K have been eliminated, the remaining
28-coordinate source satisfies a nontrivial fifth low equation. A polynomial
relation of its augmented graph sends that whole zero set into a proper
hypersurface of the 28 high target coordinates. -/
namespace MultiplicationBudget.FivefoldOcticGuard
open Polynomial Filter Topology Fivefold FivefoldSlice Rank32
noncomputable section

/-- The compressed octic coefficient in the normalized raw gauge
z₁=0, z₃=z₅+1, with g=z₀. -/
def K (z : Fin 35→ℝ) : ℝ :=
  z 2*z 5+z 3*z 4-z 0*(z 3*z 5+z 0*(z 2+z 4))

private def rawOct (z : Fin 35→ℝ) : ℝ[X] :=
  let A : ℝ[X] := X*X
  let B := (A+C (z 0)*X)*(A+C (z 1)*X)
  (B+C (z 2)*X+C (z 3)*A)*(B+C (z 4)*X+C (z 5)*A)

theorem K_is_octic_coefficient (z : Fin 35→ℝ) (gauge : z 1=0) :
    K z=(rawOct z).coeff 3-z 0*(rawOct z).coeff 4 := by
  let g:=z 0; let a:=z 2; let b:=z 3; let e:=z 4; let d:=z 5
  have E : rawOct z=X^8+C (2*g)*X^7+C (g^2+b+d)*X^6+C (a+e+g*(b+d))*X^5+
      C (b*d+g*(a+e))*X^4+C (a*d+b*e)*X^3+C (a*e)*X^2 := by
    simp only [rawOct,g,a,b,e,d,gauge,map_zero,zero_mul,add_zero,map_add,map_mul,map_pow,map_ofNat]; ring
  rw [E]
  simp only [coeff_add,coeff_C_mul,coeff_X_pow]
  norm_num [K,g,a,b,e,d]

abbrev P28 := Fin 28→ℝ
abbrev R28 := MvPolynomial (Fin 28) ℝ

/-- Coordinates are g, the sum of the two linear weights of the octic,
the second quadratic weight, weights 6…26, then readout weights 31…34.
The solved coefficient of the first octic linear operand uses K=0 and
the unit difference of its two quadratic weights. -/
private def singularWeights {R : Type*} [CommRing R] (x : Fin 28→R) (i : Fin 35) : R :=
  let g:=x 0; let V:=x 1; let d:=x 2; let b:=d+1
  let a:=b*V-g*(b*d+g*V)
  if i.val=0 then g else if i.val=1 then 0 else if i.val=2 then a else if i.val=3 then b
  else if i.val=4 then V-a else if i.val=5 then d
  else if h : i.val<27 then x ⟨i.val-3,by omega⟩
  else if i.val<31 then 0 else x ⟨i.val-7,by omega⟩

private def extract (z : Fin 35→ℝ) (i : Fin 28) : ℝ :=
  if i.val=0 then z 0 else if i.val=1 then z 2+z 4 else if i.val=2 then z 5
  else if h : i.val<24 then z ⟨i.val+3,by omega⟩ else z ⟨i.val+7,by omega⟩

private def trim (z : Fin 35→ℝ) (i : Fin 35) : ℝ :=
  if 27 ≤ i.val ∧ i.val<31 then 0 else z i

private theorem extract_spec (z : Fin 35→ℝ) (one : z 1=0) (unit : z 3=z 5+1) (h : K z=0) :
    singularWeights (extract z)=trim z := by
  have A : (z 5+1)*(z 2+z 4)-z 0*((z 5+1)*z 5+z 0*(z 2+z 4))=z 2 := by
    unfold K at h; rw [unit] at h; linear_combination h
  have E : z 2+z 4-((z 5+1)*(z 2+z 4)-z 0*((z 5+1)*z 5+z 0*(z 2+z 4)))=z 4 := by rw [A]; ring
  funext i
  by_cases lt : i.val<6
  · have options : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by
      have iv : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 := by omega
      rcases iv with h|h|h|h|h|h <;> simp [Fin.ext_iff,h]
    rcases options with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | rfl | exact A | exact E | exact one.symm | exact unit.symm
  · by_cases mid : i.val<27
    · have idx : i.val-3+3=i.val := by omega
      simp only [singularWeights,if_neg (by omega : i.val≠0),if_neg (by omega : i.val≠1),
        if_neg (by omega : i.val≠2),if_neg (by omega : i.val≠3),if_neg (by omega : i.val≠4),
        if_neg (by omega : i.val≠5),dif_pos mid,extract,
        if_neg (by omega : i.val-3≠0),if_neg (by omega : i.val-3≠1),if_neg (by omega : i.val-3≠2),
        dif_pos (by omega : i.val-3<24),trim,if_neg (by omega : ¬(27 ≤ i.val ∧ i.val<31))]
      congr 1; exact Fin.ext idx
    · by_cases last : i.val<31
      · simp [singularWeights,trim,show 27 ≤ i.val by omega,last,mid,show i.val≠0 by omega,show i.val≠1 by omega,
          show i.val≠2 by omega,show i.val≠3 by omega,show i.val≠4 by omega,show i.val≠5 by omega]
      · simp only [singularWeights,if_neg (by omega : i.val≠0),if_neg (by omega : i.val≠1),
          if_neg (by omega : i.val≠2),if_neg (by omega : i.val≠3),if_neg (by omega : i.val≠4),
          if_neg (by omega : i.val≠5),dif_neg mid,if_neg last,extract,
          if_neg (by omega : i.val-7≠0),if_neg (by omega : i.val-7≠1),if_neg (by omega : i.val-7≠2),
          dif_neg (by omega : ¬ i.val-7<24),trim,if_neg (by omega : ¬(27 ≤ i.val ∧ i.val<31))]
        congr 1; apply Fin.ext; dsimp only; omega

private def low (z : Fin 35→ℝ) : ℝ[X] :=
  C (z 27)+C (z 28)*X+C (z 29)*X^2+C (z 30)*(X^4+C (z 0)*X^3)

private theorem readout (a b c d e f g h : ℝ) (B C₈ D E F : ℝ[X]) :
    C a+C b*X+C c*(X*X)+C d*B+C e*C₈+C f*D+C g*E+C h*F =
    C 0+C 0*X+C 0*(X*X)+C 0*B+C e*C₈+C f*D+C g*E+C h*F+
      (C a+C b*X+C c*X^2+C d*B) := by simp only [map_zero,zero_mul,zero_add,sq]; abel

private theorem trim_output (s : Shape) (z : Fin 35→ℝ) (gauge : z 1=0) :
    wire s (fun i=>C (z i)) X=wire s (fun i=>C (trim z i)) X+low z := by
  let B := (X*X+C (z 0)*X)*(X*X+C (z 1)*X)
  have eq : B=X^4+C (z 0)*X^3 := by dsimp [B]; rw [gauge]; simp; ring
  unfold low
  rw [←eq]
  cases s <;> exact readout (z 27) (z 28) (z 29) (z 30) (z 31) (z 32) (z 33) (z 34) B _ _ _ _

private def sourceOutput {R : Type*} [CommRing R] (s : Shape) (x : Fin 28→R) : R[X] :=
  wire s (fun i=>C (singularWeights x i)) X

def highRows (v : Vec) (j : Fin 28) : ℝ := v ⟨j.val+5,by omega⟩

private def imagePolys (s : Shape) (j : Fin 28) : R28 :=
  (sourceOutput s (fun i=>MvPolynomial.X i)).coeff (j.val+5)

private def constraint (s : Shape) : R28 :=
  let P := sourceOutput s (fun i=>MvPolynomial.X i : Fin 28→R28)
  P.coeff 3-MvPolynomial.X 0*P.coeff 4

private theorem sourceOutput_map {R L : Type*} [CommRing R] [CommRing L] (φ : R→+*L)
    (s : Shape) (x : Fin 28→R) : (sourceOutput s x).map φ=sourceOutput s (φ ∘ x) := by
  have par (i : Fin 35) : φ (singularWeights x i)=singularWeights (φ ∘ x) i := by
    unfold singularWeights; split_ifs <;> simp
  let hom := Polynomial.mapRingHom φ
  have M := Rank32.wire_map s hom hom.map_add hom.map_mul (fun i=>C (singularWeights x i)) X
  have eq : hom ∘ (fun i=>C (singularWeights x i))=(fun i=>C (singularWeights (φ∘x) i)) := by
    funext i; simp only [hom,Function.comp_apply,coe_mapRingHom,map_C,par]
  rw [eq,show hom X=X by simp [hom]] at M
  exact M

private theorem eval_output (s : Shape) (x : P28) (i : ℕ) :
    MvPolynomial.eval x ((sourceOutput s (fun j=>MvPolynomial.X j : Fin 28→R28)).coeff i) =
      (sourceOutput s x).coeff i := by
  rw [←coeff_map,sourceOutput_map]
  simp [Function.comp_def]

private theorem eval_constraint (s : Shape) (x : P28) :
    MvPolynomial.eval x (constraint s)=(sourceOutput s x).coeff 3-x 0*(sourceOutput s x).coeff 4 := by
  simp only [constraint,map_sub,map_mul,MvPolynomial.eval_X,eval_output]

/-- On the K=0 source let the final readout select D, take g=0, and add X
and X² respectively in its two factors. The coefficient of X³ is one. -/
private theorem constraint_ne (s : Shape) : constraint s≠0 := by
  let u : P28 := ![0,0,0,1,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0]
  let w : Fin 35→ℝ := ![0,0,0,1,0,0,1,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0]
  have W : singularWeights u=w := by
    funext i
    fin_cases i <;> first | rfl | (norm_num [singularWeights,u,w] <;> rfl)
  have shape : sourceOutput s u=(X^4+X)*((X^4+X^2)*X^4+X^2) := by
    unfold sourceOutput; rw [W]
    let A : ℝ[X] := X*X
    let B := (A+C (w 0)*X)*(A+C (w 1)*X)
    let G := (B+C (w 2)*X+C (w 3)*A)*(B+C (w 4)*X+C (w 5)*A)
    let D := (B+C (w 6)*X+C (w 7)*A)*(G+C (w 8)*X+C (w 9)*A+C (w 10)*B)
    have eb : B=X^4 := by change (X*X+C 0*X)*(X*X+C 0*X)=_; simp; ring
    have eg : G=(X^4+X^2)*X^4 := by
      change (B+C 0*X+C 1*A)*(B+C 0*X+C 0*A)=_
      simp [eb,A,sq]
    have ed : D=(X^4+X)*((X^4+X^2)*X^4+X^2) := by
      change (B+C 1*X+C 0*A)*(G+C 0*X+C 1*A+C 0*B)=_
      simp [eb,eg,A,sq]
    rw [←ed]
    cases s <;> change C 0+C 0*X+C 0*A+C 0*B+C 0*G+C 1*D+C 0*_+C 0*_ = D <;>
      simp only [map_zero,map_one,zero_mul,add_zero,zero_add,one_mul]
  have eq : (sourceOutput s u).coeff 3=1 := by
    rw [shape]
    have id : ((X:ℝ[X])^4+X)*((X^4+X^2)*X^4+X^2)=X^12+X^10+X^9+X^7+X^6+X^3 := by ring
    rw [id]; norm_num [coeff_X_pow]
  intro zero
  have h := eval_constraint s u
  rw [zero,map_zero,eq,show u 0=0 by rfl] at h
  norm_num at h

private theorem low_invariants (z : Fin 35→ℝ) :
    (low z).natDegree≤4 ∧ (low z).coeff 3=z 0*(low z).coeff 4 := by
  have e : low z=C (z 27)+C (z 28)*X+C (z 29)*X^2+C (z 30)*X^4+C (z 30*z 0)*X^3 := by
    simp only [low,map_mul]; ring
  rw [e]
  refine ⟨by compute_degree!,?_⟩
  simp only [coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C]
  norm_num; ring

private theorem capture (s : Shape) (z : Fin 35→ℝ) (h1 : z 1=0) (h3 : z 3=z 5+1) (hK : K z=0)
    (v : Slice) (coords : ∀ i : Fin 33, v.val i=(wire s (fun j=>C (z j)) X).coeff i) :
    let x := extract z
    MvPolynomial.eval x (constraint s)=0 ∧
    (∀ j, highRows v.val j=MvPolynomial.eval x (imagePolys s j)) := by
  let x := extract z
  have emit : sourceOutput s x=wire s (fun i=>C (trim z i)) X := by unfold sourceOutput; rw [extract_spec z h1 h3 hK]
  have eq : wire s (fun j=>C (z j)) X=sourceOutput s x+low z := by rw [emit]; exact trim_output s z h1
  have co (i : Fin 33) := coords i
  simp only [eq,coeff_add] at co
  have l3 := v.property.2 3 (by decide)
  have l4 := v.property.2 4 (by decide)
  have a := (co 3).symm.trans l3
  have b := (co 4).symm.trans l4
  change (sourceOutput s x).coeff 3+(low z).coeff 3=0 at a
  change (sourceOutput s x).coeff 4+(low z).coeff 4=0 at b
  refine ⟨?_,?_⟩
  · rw [eval_constraint]
    change (sourceOutput s x).coeff 3-z 0*(sourceOutput s x).coeff 4=0
    linear_combination a-z 0*b-(low_invariants z).2
  · intro j
    change v.val ⟨j.val+5,_⟩=MvPolynomial.eval x ((sourceOutput s (fun i=>MvPolynomial.X i : Fin 28→R28)).coeff (j.val+5))
    rw [eval_output,co]
    simp only [coeff_eq_zero_of_natDegree_lt ((low_invariants z).1.trans_lt (by omega : 4 < j.val+5)),add_zero]

open private MultiplicationBudget.Degree32BGeneric.guard_relation
  MultiplicationBudget.Degree32BGeneric.polyMap from MatrixCertificates.Degree32BGeneric
open private MultiplicationBudget.GenericExact.normalized_full from MatrixCertificates.MultiplicationGenericExact

private theorem polynomial_nonzero_dense (G : R28) (nz : G≠0) :
    Dense {x : P28 | MvPolynomial.eval x G≠0} := by
  intro w
  by_contra miss
  apply nz
  apply Dimension.zero_of_vanish_on_open _ isClosed_closure.isOpen_compl ⟨w,miss⟩
  intro v hv
  by_contra nonzero
  exact hv (subset_closure (show v∈{y : P28 | MvPolynomial.eval y G≠0} from nonzero))

/-- The constant term of a primitive graph relation gives a nonzero
equation on the whole image of the singular source, including all values
where the coefficient of the degree-twelve readout vanishes. -/
private theorem hypersurface_image (s : Shape) :
    ∃ H : R28, H≠0 ∧ ∀ x : P28, MvPolynomial.eval x (constraint s)=0 →
      MvPolynomial.eval (fun i=>MvPolynomial.eval x (imagePolys s i)) H=0 := by
  let F := imagePolys s
  let g := constraint s
  let f (x : P28) (i : Fin 28) := MvPolynomial.eval x (F i)
  obtain ⟨Q,hn,rel⟩ := MultiplicationBudget.Degree32BGeneric.guard_relation F g
  let R := (MvPolynomial.finSuccEquiv ℝ 28).symm Q
  let pair (x : P28) : Fin 29→ℝ := Fin.cons (MvPolynomial.eval x g) (f x)
  have eq (x : P28) : MvPolynomial.eval (pair x) R =
      (Q.map (MvPolynomial.eval (f x))).eval (MvPolynomial.eval x g) := by
    dsimp only [pair,R]; rw [MvPolynomial.eval_eq_eval_mv_eval',AlgEquiv.apply_symm_apply]
  have cont : Continuous pair := by
    apply continuous_pi; intro i
    refine Fin.cases ?_ (fun j=>?_) i
    · simpa only [pair,Fin.cons_zero] using MvPolynomial.continuous_eval g
    · simpa only [pair,Fin.cons_succ,f] using MvPolynomial.continuous_eval (F _)
  have zero : IsClosed {x : P28 | MvPolynomial.eval (pair x) R=0} :=
    isClosed_eq ((MvPolynomial.continuous_eval R).comp cont) continuous_const
  have subs : {x : P28 | MvPolynomial.eval x g≠0} ⊆ {x : P28 | MvPolynomial.eval (pair x) R=0} := by
    intro x hx
    change MvPolynomial.eval (pair x) R=0
    rw [eq]; exact rel x hx
  refine ⟨Q.coeff 0,hn,?_⟩
  intro x singular
  have h := closure_minimal subs zero (polynomial_nonzero_dense g (constraint_ne s) x)
  change MvPolynomial.eval (pair x) R=0 at h
  rw [eq,singular,←coeff_zero_eq_eval_zero,coeff_map] at h
  exact h

/-- Exact normalized raw-wire witnesses with nonzero compressed octic
coefficient. The target itself lies on the intrinsic fivefold slice. -/
def regularSlice : Set Slice :=
  {v | ∃ s : Shape, ∃ z : Fin 35→ℝ, z 1=0 ∧ z 3=z 5+1 ∧ K z≠0 ∧
    ∀ i : Fin 33, v.val i=(wire s (fun j=>C (z j)) X).coeff i}

theorem regular_subset : regularSlice ⊆ exactSlice := by
  rintro v ⟨s,z,_,_,_,entries⟩
  exact ⟨v.property.1,s,z,entries⟩

/-- The images of *all* normalized singular witnesses in all three shapes
are contained in one proper algebraic hypersurface of the fivefold slice. -/
theorem singular_image_hypersurface :
    ∃ H : R28, H≠0 ∧ ∀ (v : Slice) (s : Shape) (z : Fin 35→ℝ), z 1=0 → z 3=z 5+1 → K z=0 →
      (∀ i : Fin 33, v.val i=(wire s (fun j=>C (z j)) X).coeff i) →
      MvPolynomial.eval (highRows v.val) H=0 := by
  classical
  choose P nz excluded using hypersurface_image
  refine ⟨P .square16*P .product20*P .product24,mul_ne_zero (mul_ne_zero (nz _) (nz _)) (nz _),?_⟩
  intro v s z one unit zeroK entries
  obtain ⟨eq,rows⟩ := capture s z one unit zeroK v entries
  have h : MvPolynomial.eval (highRows v.val) (P s)=0 :=
    (funext rows).symm ▸ excluded s (extract z) eq
  rw [map_mul,map_mul]
  cases s <;> simp only [h,zero_mul,mul_zero]

/-- On a nonempty principal open in the actual coefficient coordinates
5,…,32 the K≠0 restriction preserves exact chart membership. -/
theorem regular_exact_generic :
    ∃ H : R28, H≠0 ∧ ∀ v : Slice, MvPolynomial.eval (highRows v.val) H≠0 →
      (v∈exactSlice ↔ v∈regularSlice) := by
  obtain ⟨H,ne,excluded⟩ := singular_image_hypersurface
  refine ⟨H,ne,?_⟩
  intro v nonzero
  refine ⟨?_,fun h=>regular_subset h⟩
  rintro ⟨_,s,z,ev⟩
  obtain ⟨y,one,unit,identity⟩ := MultiplicationBudget.GenericExact.normalized_full s z
  have ey (i : Fin 33) : v.val i=(wire s (fun j=>C (y j)) X).coeff i := by rw [←identity]; exact ev i
  refine ⟨s,y,one,unit,?_,ey⟩
  intro hK
  exact nonzero (excluded v s y one unit hK ey)

private def pad (x : P28) (i : Fin 33) : ℝ :=
  if h : i.val<5 then 0 else x ⟨i.val-5,by omega⟩

private theorem high_pad (x : P28) : highRows (pad x)=x := by
  funext j
  change (if h : j.val+5<5 then (0:ℝ) else x ⟨j.val+5-5,by omega⟩)=x j
  rw [dif_neg (by omega : ¬ j.val+5<5)]
  exact congrArg x (Fin.ext (by simp))

private theorem padding (v : Slice) : pad (highRows v.val)=v.val := by
  funext i
  by_cases h : i.val<5
  · rw [pad,dif_pos h,v.property.2 i h]
  · simp only [pad,dif_neg h,highRows]
    apply congrArg v.val; apply Fin.ext; dsimp only; omega

private theorem pad_mem (x : P28) (nz : x 27≠0) : pad x∈FivefoldSlice.slice :=
  ⟨nz,fun i h=>by simp only [pad,dif_pos h]⟩

private theorem high_cont : Continuous highRows := continuous_pi fun _=>continuous_apply _
private theorem pad_cont : Continuous pad := by
  apply continuous_pi; intro i
  by_cases h : i.val<5 <;> simp [pad,h] <;> fun_prop

private theorem principal_dense_slice (H : R28) (nz : H≠0) :
    Dense {v : Slice | MvPolynomial.eval (highRows v.val) H≠0} := by
  let U := {x : P28 | MvPolynomial.eval x (MvPolynomial.X 27*H)≠0}
  have den : Dense U := polynomial_nonzero_dense _ (mul_ne_zero (MvPolynomial.X_ne_zero _) nz)
  have subset : pad '' U ⊆ Subtype.val '' {v : Slice | MvPolynomial.eval (highRows v.val) H≠0} := by
    rintro _ ⟨x,nonzero,rfl⟩
    change MvPolynomial.eval x (MvPolynomial.X 27*H)≠0 at nonzero
    rw [map_mul,MvPolynomial.eval_X,mul_ne_zero_iff] at nonzero
    exact ⟨⟨pad x,pad_mem x nonzero.1⟩,by simpa only [Set.mem_setOf_eq,high_pad] using nonzero.2,rfl⟩
  intro v
  rw [closure_subtype]
  exact closure_mono subset (image_closure_subset_closure_image pad_cont ⟨highRows v.val,den _,padding v⟩)

theorem dense_regular_iff : Dense regularSlice ↔ Dense exactSlice := by
  refine ⟨fun h=>h.mono regular_subset,?_⟩
  intro allCharts
  obtain ⟨H,nz,same⟩ := regular_exact_generic
  let U := {v : Slice | MvPolynomial.eval (highRows v.val) H≠0}
  have openU : IsOpen U := isOpen_ne_fun ((MvPolynomial.continuous_eval H).comp
    (high_cont.comp continuous_subtype_val)) continuous_const
  rw [dense_iff_inter_open]
  intro V openV ne
  obtain ⟨_,good,inside⟩ := (principal_dense_slice H nz).exists_mem_open openV ne
  have has : (V∩U).Nonempty := ⟨_,inside,good⟩
  obtain ⟨y,hy,part⟩ := allCharts.exists_mem_open (openV.inter openU) has
  exact ⟨y,part.1,(same y part.2).mp hy⟩

theorem dSix_eq_32_iff_regular_fivefold : dSix=32 ↔ Dense regularSlice :=
  dSix_eq_32_iff_intrinsic_fivefold.trans dense_regular_iff.symm

#print axioms K_is_octic_coefficient
#print axioms singular_image_hypersurface
#print axioms regular_exact_generic
#print axioms dense_regular_iff
#print axioms dSix_eq_32_iff_regular_fivefold
end
end MultiplicationBudget.FivefoldOcticGuard