import MatrixCertificates.Degree32BGeneric
import MatrixCertificates.MultiplicationOddFiber

/-! The 33-coordinate normalized input chart preserves each entire 35-weight
wire image. On the common principal open obtained from these square maps
and the classification, Euclidean closure membership is exact membership. -/
namespace MultiplicationBudget.GenericExact
open Polynomial Rank32
noncomputable section

private def quart (g : ℝ) : ℝ[X] := X^4+C g*X^3
private def octProd (g a b e d : ℝ) : ℝ[X] :=
  (quart g+C a*X+C b*(X*X))*(quart g+C e*X+C d*(X*X))

private theorem expand_oct (g a b e d : ℝ) :
    octProd g a b e d = (quart g)^2+C (b+d)*quart g*(X*X)+C (a+e)*quart g*X+
      C (b*d)*quart g+C (a*d+b*e-g*b*d)*X^3+C (a*e)*(X*X) := by
  simp only [octProd,quart,map_add,map_mul,map_sub]; ring

/-- Fixing the difference between the two quadratic weights to one takes
no discriminant or nonvanishing hypothesis. -/
private theorem normalize_oct (g a b e d : ℝ) :
    ∃ A B E D m n : ℝ, B=D+1 ∧
      octProd g a b e d = octProd g A B E D+C m*quart g+C n*(X*X) := by
  let B := (b+d+1)/2
  let D := (b+d-1)/2
  let A := B*(a+e)-(a*d+b*e-g*b*d+g*B*D)
  let E := a+e-A
  have h₁ : B=D+1 := by dsimp [B,D]; ring
  have h₂ : B+D=b+d := by dsimp [B,D]; ring
  have h₃ : A+E=a+e := by dsimp [E]; ring
  have h₄ : A*D+B*E-g*B*D=a*d+b*e-g*b*d := by dsimp [E,A,B,D]; ring
  refine ⟨A,B,E,D,b*d-B*D,a*e-A*E,h₁,?_⟩
  rw [expand_oct,expand_oct,h₂,h₃,h₄]
  simp only [map_sub,map_mul]; ring

private def q₄ (z : Fin 35→ℝ) : ℝ[X] :=
  (X*X+C (z 0)*X)*(X*X+C (z 1)*X)
private def q₈ (z : Fin 35→ℝ) : ℝ[X] :=
  (q₄ z+C (z 2)*X+C (z 3)*(X*X))*(q₄ z+C (z 4)*X+C (z 5)*(X*X))
private def q₁₂ (z : Fin 35→ℝ) : ℝ[X] :=
  (q₄ z+C (z 6)*X+C (z 7)*(X*X))*(q₈ z+C (z 8)*X+C (z 9)*(X*X)+C (z 10)*q₄ z)

private def finish (s : Shape) (z : Fin 35→ℝ) (b c d : ℝ[X]) : ℝ[X] :=
  let a : ℝ[X] := X*X
  let p (i : Fin 35) := C (z i)
  let pair := match s with
    | .square16 =>
      let e := (b+p 11*X+p 12*a)*(d+p 13*X+p 14*a+p 15*b+p 16*c)
      (e,(e+p 17*X+p 18*a+p 19*b+p 20*c+p 21*d)*(e+p 22*X+p 23*a+p 24*b+p 25*c+p 26*d))
    | .product20 =>
      let e := (c+p 11*X+p 12*a+p 13*b)*(d+p 14*X+p 15*a+p 16*b+p 17*c)
      (e,(d+p 18*X+p 19*a+p 20*b+p 21*c)*(e+p 22*X+p 23*a+p 24*b+p 25*c+p 26*d))
    | .product24 =>
      let e := (d+p 11*X+p 12*a+p 13*b+p 14*c)*(d+p 15*X+p 16*a+p 17*b+p 18*c)
      (e,(c+p 19*X+p 20*a+p 21*b)*(e+p 22*X+p 23*a+p 24*b+p 25*c+p 26*d))
  p 27+p 28*X+p 29*a+p 30*b+p 31*c+p 32*d+p 33*pair.1+p 34*pair.2

private theorem finish_wire (s : Shape) (z : Fin 35→ℝ) :
    wire s (fun i=>C (z i)) X=finish s z (q₄ z) (q₈ z) (q₁₂ z) := by cases s <;> rfl

private theorem rebaseB (b : ℝ[X]) (β i j : ℝ) :
    b+C β*(X*X)+C i*X+C j*(X*X)=b+C i*X+C (j+β)*(X*X) := by rw [map_add]; ring

private theorem rebaseC (b c : ℝ[X]) (β m n i j k : ℝ) :
    c+C m*b+C n*(X*X)+C i*X+C j*(X*X)+C k*(b+C β*(X*X)) =
    c+C i*X+C (j+n+k*β)*(X*X)+C (k+m)*b := by simp only [map_add,map_mul]; ring

private theorem rebaseMerged (b c : ℝ[X]) (β m i j k : ℝ) :
    c+C m*b+C i*X+C j*(X*X)+C k*(b+C β*(X*X)) =
    c+C i*X+C (j+k*β)*(X*X)+C (k+m)*b := by simp only [map_add,map_mul]; ring

private theorem rebaseRow (b c r : ℝ[X]) (β m n i j k l : ℝ) :
    r+C i*X+C j*(X*X)+C k*(b+C β*(X*X))+C l*(c+C m*b+C n*(X*X)) =
    r+C i*X+C (j+k*β+l*n)*(X*X)+C (k+l*m)*b+C l*c := by simp only [map_add,map_mul]; ring

/-- Weights 11 through 34 after the simultaneous changes to the quartic
and octic registers. The degree-twelve register and the final two products
are preserved exactly. -/
private def suffix (s : Shape) (z : Fin 35→ℝ) (β m n : ℝ) : Fin 24→ℝ :=
  let r (i j k : Fin 35) := z i+z j*β+z k*n
  let t (i j : Fin 35) := z i+z j*m
  match s with
  | .square16 =>
    ![z 11,z 12+β,z 13,r 14 15 16,t 15 16,z 16,z 17,r 18 19 20,t 19 20,z 20,z 21,
      z 22,r 23 24 25,t 24 25,z 25,z 26,z 27,z 28,r 29 30 31,t 30 31,z 31,z 32,z 33,z 34]
  | .product20 =>
    ![z 11,z 12+n+z 13*β,z 13+m,z 14,r 15 16 17,t 16 17,z 17,z 18,r 19 20 21,t 20 21,z 21,
      z 22,r 23 24 25,t 24 25,z 25,z 26,z 27,z 28,r 29 30 31,t 30 31,z 31,z 32,z 33,z 34]
  | .product24 =>
    ![z 11,r 12 13 14,t 13 14,z 14,z 15,r 16 17 18,t 17 18,z 18,z 19,z 20+n+z 21*β,z 21+m,
      z 22,r 23 24 25,t 24 25,z 25,z 26,z 27,z 28,r 29 30 31,t 30 31,z 31,z 32,z 33,z 34]

private theorem rebased_finish (s : Shape) (z : Fin 35→ℝ) (β m n : ℝ)
    (first : Fin 11→ℝ) (b c d : ℝ[X]) :
    finish s z (b+C β*(X*X)) (c+C m*b+C n*(X*X)) d =
      finish s (Fin.append first (suffix s z β m n)) b c d := by
  cases s <;> simp only [finish,rebaseRow,rebaseB,rebaseMerged] <;> rfl

private theorem normalized_full (s : Shape) (z : Fin 35→ℝ) :
    ∃ y : Fin 35→ℝ, y 1=0 ∧ y 3=y 5+1 ∧
      wire s (fun i=>C (z i)) X = wire s (fun i=>C (y i)) X := by
  let g := z 0+z 1
  let β := z 0*z 1
  have B₀ : q₄ z=quart g+C β*(X*X) := by simp only [q₄,quart,g,β,map_add,map_mul]; ring
  obtain ⟨a,b,e,d,m,n,diff,oct⟩ := normalize_oct g (z 2) (z 3+β) (z 4) (z 5+β)
  let first : Fin 11→ℝ := ![g,0,a,b,e,d,z 6,z 7+β,z 8,z 9+n+z 10*β,z 10+m]
  let y : Fin 35→ℝ := Fin.append first (suffix s z β m n)
  have B : q₄ y=quart g := by
    change (X*X+C g*X)*(X*X+C 0*X)=_
    simp only [map_zero,zero_mul,add_zero,quart]; ring
  have H : q₈ y=octProd g a b e d := by
    change (q₄ y+C a*X+C b*(X*X))*(q₄ y+C e*X+C d*(X*X))=_
    rw [B]; rfl
  have C₀ : q₈ z=q₈ y+C m*q₄ y+C n*(X*X) := by
    rw [H,B,←oct]
    simp only [q₈,B₀,rebaseB,octProd]
  have D₀ : q₁₂ z=q₁₂ y := by
    change (q₄ z+C (z 6)*X+C (z 7)*(X*X))*(q₈ z+C (z 8)*X+C (z 9)*(X*X)+C (z 10)*q₄ z) =
      (q₄ y+C (z 6)*X+C (z 7+β)*(X*X))*(q₈ y+C (z 8)*X+C (z 9+n+z 10*β)*(X*X)+C (z 10+m)*q₄ y)
    rw [show q₄ z=q₄ y+C β*(X*X) by rw [B,B₀],C₀,rebaseB,rebaseC]
  refine ⟨y,rfl,diff,?_⟩
  rw [finish_wire,finish_wire,D₀,C₀,show q₄ z=q₄ y+C β*(X*X) by rw [B,B₀]]
  exact rebased_finish s z β m n first (q₄ y) (q₈ y) (q₁₂ y)

private def compress (y : Fin 35→ℝ) (i : Fin 33) : ℝ :=
  if i.val=0 then y 0 else if i.val=1 then y 2 else y ⟨i.val+2,by omega⟩

private theorem compress_spec (y : Fin 35→ℝ) (h₁ : y 1=0) (h₃ : y 3=y 5+1) (i : Fin 35) :
    MvPolynomial.eval (compress y) (OddFiber.normalizedWeights i)=y i := by
  fin_cases i <;> norm_num [OddFiber.normalizedWeights,compress,h₁,h₃] <;> first | rfl | exact h₃.symm

/-- Every actual 35-weight wire of the chosen shape has exactly the same
polynomial output at an assignment of the 33 normalized real weights. -/
theorem all_wires_normalize (s : Shape) (z : Fin 35→ℝ) :
    ∃ v : Fin 33→ℝ, wire s (fun i=>C (z i)) X =
      wire s (fun i=>C (MvPolynomial.eval v (OddFiber.normalizedWeights i))) X := by
  obtain ⟨y,h₁,h₃,eq⟩ := normalized_full s z
  exact ⟨compress y,by simpa only [compress_spec y h₁ h₃] using eq⟩

abbrev Target := Fin 33→ℝ
abbrev Relation := MvPolynomial (Fin 33) ℝ

/-- Exact coefficient image of the square normalized chart. -/
def chartImage (s : Shape) : Set Target :=
  Set.range (fun v : Target => fun i : Fin 33 => MvPolynomial.eval v
    (OddFiber.wireRows s OddFiber.normalizedWeights i))

private theorem eval_row (s : Shape) (v : Target) (i : Fin 33) :
    MvPolynomial.eval v (OddFiber.wireRows s OddFiber.normalizedWeights i) =
      (wire s (fun j=>C (MvPolynomial.eval v (OddFiber.normalizedWeights j))) X).coeff i := by
  let φ := Polynomial.mapRingHom (MvPolynomial.eval v)
  have m := wire_map s φ φ.map_add φ.map_mul (fun j=>C (OddFiber.normalizedWeights j)) X
  have weights : φ ∘ (fun j=>C (OddFiber.normalizedWeights j)) =
      fun j=>C (MvPolynomial.eval v (OddFiber.normalizedWeights j)) := by funext j; simp [φ]
  rw [weights,show φ X=X by simp [φ]] at m
  exact (coeff_map _ _).symm.trans (congrArg (fun p : ℝ[X] => p.coeff i) m)

theorem chartImage_iff_actual (s : Shape) (v : Target) :
    v ∈ chartImage s ↔ ∃ z : Fin 35→ℝ, ∀ i : Fin 33, v i=(wire s (fun j=>C (z j)) X).coeff i := by
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨_,fun i=>eval_row s w i⟩
  · rintro ⟨z,coords⟩
    obtain ⟨w,eq⟩ := all_wires_normalize s z
    exact ⟨w,funext (fun i=> (eval_row s w i).trans ((congrArg (fun p : ℝ[X] => p.coeff i) eq).symm.trans (coords i).symm))⟩

open private MultiplicationBudget.Degree32BGeneric.generic_square_exact
  MultiplicationBudget.Degree32BGeneric.flaggedRange from MatrixCertificates.Degree32BGeneric

private theorem chart_principal (s : Shape) :
    ∃ P : Relation, P≠0 ∧ ∀ v : Target, MvPolynomial.eval v P≠0 →
      (v∈closure (chartImage s) ↔ v∈chartImage s) := by
  let F := OddFiber.wireRows s OddFiber.normalizedWeights
  obtain ⟨P,nz,exactAt⟩ := MultiplicationBudget.Degree32BGeneric.generic_square_exact F 1
  have eq : MultiplicationBudget.Degree32BGeneric.flaggedRange F 1=chartImage s := by
    simp [MultiplicationBudget.Degree32BGeneric.flaggedRange,chartImage,F,Set.range]
    rfl
  exact ⟨P,nz,by simpa only [eq] using exactAt⟩

def normalizedUnion : Set Target := chartImage .square16 ∪ chartImage .product20 ∪ chartImage .product24

theorem dominant_iff (v : Target) :
    v ∈ Classify32.dominantOutputs ↔ v (Fin.last 32)≠0 ∧ v∈normalizedUnion := by
  constructor
  · rintro ⟨lead,s,z,h⟩
    have mem := (chartImage_iff_actual s v).mpr ⟨z,h⟩
    refine ⟨lead,?_⟩
    cases s with
    | square16 => exact Or.inl (Or.inl mem)
    | product20 => exact Or.inl (Or.inr mem)
    | product24 => exact Or.inr mem
  · rintro ⟨lead,(a|b)|c⟩
    · exact ⟨lead,.square16,(chartImage_iff_actual _ _).mp a⟩
    · exact ⟨lead,.product20,(chartImage_iff_actual _ _).mp b⟩
    · exact ⟨lead,.product24,(chartImage_iff_actual _ _).mp c⟩

/-- One proper algebraic exception suffices for every degree-32 six-product
program. Outside it, even exact outputs of the omitted circuit families
must belong to the exact normalized union, and limits give no extra points. -/
theorem full_generic_exact :
    ∃ bad : Relation, bad≠0 ∧ ∀ v : Target, v (Fin.last 32)≠0 → MvPolynomial.eval v bad≠0 →
      (v∈closure (Upper.coefficientOutputs 32) ↔ v∈normalizedUnion) ∧
      (v∈Upper.coefficientOutputs 32 ↔ v∈normalizedUnion) := by
  obtain ⟨A,a,ca⟩ := chart_principal .square16
  obtain ⟨B,b,cb⟩ := chart_principal .product20
  obtain ⟨C,c,cc⟩ := chart_principal .product24
  obtain ⟨E,e,cover⟩ := Classify32.cover_with_hypersurface
  refine ⟨E*A*B*C,mul_ne_zero (mul_ne_zero (mul_ne_zero e a) b) c,?_⟩
  intro v lead nz
  simp only [map_mul,mul_ne_zero_iff] at nz
  obtain ⟨⟨⟨ee,ea⟩,eb⟩,ec⟩ := nz
  have fromLimit (mem : v∈closure (Upper.coefficientOutputs 32)) : v∈normalizedUnion := by
    have u := closure_mono cover mem
    rw [closure_union] at u
    have exc : v ∉ closure {w | MvPolynomial.eval w E=0} := by
      rw [(isClosed_eq (MvPolynomial.continuous_eval _) continuous_const).closure_eq]
      exact ee
    have inDom := u.resolve_right exc
    have inc : Classify32.dominantOutputs ⊆ normalizedUnion := fun w hw=>((dominant_iff w).mp hw).2
    have unionCl := closure_mono inc inDom
    simp only [normalizedUnion,closure_union,Set.mem_union,ca v ea,cb v eb,cc v ec] at unionCl
    exact unionCl
  have exactProg (mem : v∈normalizedUnion) : v∈Upper.coefficientOutputs 32 :=
    Classify32.dominant_subset ((dominant_iff v).mpr ⟨lead,mem⟩)
  exact ⟨⟨fromLimit,fun h=>subset_closure (exactProg h)⟩,⟨fun h=>fromLimit (subset_closure h),exactProg⟩⟩

private theorem principal_implies_dense (P : Relation) (ne : P≠0)
    (h : ∀ v : Target, v (Fin.last 32)≠0 → MvPolynomial.eval v P≠0 → v∈Upper.coefficientOutputs 32) :
    SixDenseAt 32 := by
  let U : Set Target := {v | v (Fin.last 32)≠0}
  have opn : IsOpen U := isOpen_ne_fun (continuous_apply _) continuous_const
  have cap : U ⊆ closure (Upper.coefficientOutputs 32 ∪ {v | MvPolynomial.eval v P=0}) := by
    intro v hv
    apply subset_closure
    by_cases e : MvPolynomial.eval v P=0
    · exact Or.inr e
    · exact Or.inl (h v hv e)
  exact fun v hv=> (Dimension.discard_algebraic_pieces P ne U _ _ opn (fun _ hx=>hx)).mp cap hv

/-- In the original, uncentered real coefficient space with nonzero leading
coefficient, the full decision is equivalent to exact coverage of a
principal open by the three square normalized charts. -/
theorem dSix_eq_32_iff_principal_full_union :
    dSix=32 ↔ ∃ P : Relation, P≠0 ∧ ∀ v : Target,
      v (Fin.last 32)≠0 → MvPolynomial.eval v P≠0 → v∈normalizedUnion := by
  constructor
  · intro h
    obtain ⟨P,ne,exactAt⟩ := full_generic_exact
    refine ⟨P,ne,fun v lead nz => (exactAt v lead nz).1.mp ((dSix_eq_thirty_two_iff.mp h) v lead)⟩
  · rintro ⟨P,ne,h⟩
    apply dSix_eq_thirty_two_iff.mpr
    exact principal_implies_dense P ne (fun v lead nz=>Classify32.dominant_subset
      ((dominant_iff v).mpr ⟨lead,h v lead nz⟩))

/-- A common nonempty principal open also witnesses the negative alternative.
At a miss on this open one obtains a positive-radius neighborhood outside
all exactly-degree-32 six-product outputs. -/
theorem common_open_decides :
    ∃ P : Relation, P≠0 ∧ (∃ v : Target, v (Fin.last 32)≠0 ∧ MvPolynomial.eval v P≠0) ∧
      (dSix=32 ↔ ∀ v : Target, v (Fin.last 32)≠0 → MvPolynomial.eval v P≠0 → v∈normalizedUnion) ∧
      (dSix=30 ↔ ∃ v : Target, v (Fin.last 32)≠0 ∧ MvPolynomial.eval v P≠0 ∧ v∉normalizedUnion) ∧
      ∀ v : Target, v (Fin.last 32)≠0 → MvPolynomial.eval v P≠0 → v∉normalizedUnion →
        ∃ r : ℝ, 0<r ∧ ∀ w∈Upper.coefficientOutputs 32, r≤dist v w := by
  classical
  obtain ⟨P,ne,exactAt⟩ := full_generic_exact
  have candidate : dSix=32 ↔ ∀ v : Target, v (Fin.last 32)≠0 → MvPolynomial.eval v P≠0 → v∈normalizedUnion := by
    refine ⟨fun h v lead ev => (exactAt v lead ev).1.mp (dSix_eq_thirty_two_iff.mp h v lead),?_⟩
    exact fun h=>dSix_eq_32_iff_principal_full_union.mpr ⟨P,ne,h⟩
  refine ⟨P,ne,?_,candidate,?_,?_⟩
  · have prod : MvPolynomial.X (Fin.last 32)*P≠0 := mul_ne_zero (MvPolynomial.X_ne_zero _) ne
    by_contra! none
    apply prod; apply MvPolynomial.funext
    intro v
    by_cases e : v (Fin.last 32)=0
    · simp only [map_mul,MvPolynomial.eval_X,e,zero_mul,map_zero]
    · simp only [map_mul,none v e,mul_zero,map_zero]
  · rw [show dSix=30 ↔ ¬ dSix=32 by rcases dSix_eq_thirty_or_thirty_two with h|h <;> omega,candidate]
    push_neg
    rfl
  · intro v lead nz miss
    have h : v∉closure (Upper.coefficientOutputs 32) := fun mem=>miss ((exactAt v lead nz).1.mp mem)
    rw [Metric.mem_closure_iff] at h
    push_neg at h
    exact h

#print axioms full_generic_exact
#print axioms dSix_eq_32_iff_principal_full_union
#print axioms common_open_decides
#print axioms all_wires_normalize
end
end MultiplicationBudget.GenericExact
