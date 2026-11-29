import MatrixCertificates.Degree32BLinear
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Algebra.MvPolynomial.Equiv

/-! Generic exact real membership in a square polynomial chart. Applying
the dimension bound to one extra graph coordinate supplies one algebraic
relation per source coordinate. Away from their leading coefficients those
relations prevent real preimages from escaping to infinity. -/
namespace MultiplicationBudget.Degree32BGeneric
open Polynomial Filter Topology NNReal
noncomputable section

abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev Poly (n : ℕ) := MvPolynomial (Fin n) ℝ

private def polyMap {n : ℕ} (F : Fin n → Poly n) (x : Vec n) : Vec n :=
  fun i=>MvPolynomial.eval x (F i)

private theorem graph_relation {n : ℕ} (F : Fin n → Poly n) (g : Poly n) :
    ∃ P : (Poly n)[X], P≠0 ∧ ∀ x : Vec n,
      (P.map (MvPolynomial.eval (polyMap F x))).IsRoot (MvPolynomial.eval x g) := by
  obtain ⟨q,nz,rel⟩ := Dimension.chart_relation (Nat.lt_succ_self n) (Fin.cons g F)
  refine ⟨MvPolynomial.finSuccEquiv ℝ n q,by simpa using nz,?_⟩
  intro x
  change Polynomial.eval _ _=0
  rw [← MvPolynomial.eval_eq_eval_mv_eval']
  convert rel x using 2
  congr 1; funext i; refine Fin.cases ?_ (fun j=>?_) i <;> simp [polyMap]

private theorem guard_relation {n : ℕ} (F : Fin n→Poly n) (g : Poly n) :
    ∃ Q : (Poly n)[X], Q.coeff 0 ≠ 0 ∧ ∀ x : Vec n, MvPolynomial.eval x g≠0 →
      (Q.map (MvPolynomial.eval (polyMap F x))).IsRoot (MvPolynomial.eval x g) := by
  obtain ⟨P,ne,rel⟩ := graph_relation F g
  obtain ⟨Q,eq⟩ := (X_pow_dvd_iff (f:=P) (n:=P.natTrailingDegree)).mpr
    fun _ h => coeff_eq_zero_of_lt_natTrailingDegree h
  refine ⟨Q,?_,?_⟩
  · have h : P.coeff P.natTrailingDegree ≠ 0 := trailingCoeff_nonzero_iff_nonzero.mpr ne
    have co := congrArg (fun r : (Poly n)[X] => r.coeff P.natTrailingDegree) eq
    simp only [coeff_X_pow_mul',le_refl,if_true,Nat.sub_self] at co
    exact co ▸ h
  · intro x hx
    have h := rel x
    rw [eq,Polynomial.map_mul,Polynomial.map_pow,map_X,IsRoot.def,eval_mul,eval_pow,eval_X] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hx)

private def rootBound {n : ℕ} (P : (Poly n)[X]) (y : Vec n) : ℝ≥0 :=
  (∑ i ∈ Finset.range P.natDegree, ‖MvPolynomial.eval y (P.coeff i)‖₊) /
    ‖MvPolynomial.eval y P.leadingCoeff‖₊ + 1

private theorem rootBound_cont {n : ℕ} (P : (Poly n)[X]) (y : Vec n)
    (nz : MvPolynomial.eval y P.leadingCoeff ≠ 0) : ContinuousAt (rootBound P) y := by
  unfold rootBound
  apply ContinuousAt.add _ continuousAt_const
  apply ContinuousAt.div
  · exact (continuous_finset_sum _ fun i _ => (MvPolynomial.continuous_eval _).nnnorm).continuousAt
  · exact (MvPolynomial.continuous_eval _).nnnorm.continuousAt
  · exact nnnorm_ne_zero_iff.mpr nz

private theorem coord_bound {n : ℕ} (P : (Poly n)[X]) (y : Vec n) (t : ℝ)
    (nz : MvPolynomial.eval y P.leadingCoeff ≠ 0)
    (root : (P.map (MvPolynomial.eval y)).IsRoot t) : ‖t‖₊ ≤ rootBound P y := by
  have lead := leadingCoeff_map_of_leadingCoeff_ne_zero _ nz
  have d := natDegree_map_of_leadingCoeff_ne_zero _ nz
  have ne : P.map (MvPolynomial.eval y)≠0 := leadingCoeff_ne_zero.mp (lead ▸ nz)
  apply (root.norm_lt_cauchyBound ne).le.trans
  simp only [cauchyBound,rootBound,d,lead,coeff_map,add_le_add_iff_right]
  gcongr
  exact Finset.sup_le fun j hj => Finset.single_le_sum (f:=fun i=>‖MvPolynomial.eval y (P.coeff i)‖₊) (fun i _ => zero_le _) hj

private def flaggedRange {n : ℕ} (F : Fin n→Poly n) (g : Poly n) : Set (Vec n) :=
  polyMap F '' {x | MvPolynomial.eval x g ≠ 0}

/-- The real image of the polynomial chart restricted by one nonvanishing
guard is relatively closed away from an explicitly existential algebraic
exception. The number of source and target variables is the same. -/
private theorem generic_square_exact {n : ℕ} (F : Fin n→Poly n) (g : Poly n) :
    ∃ bad : Poly n, bad≠0 ∧ ∀ y : Vec n, MvPolynomial.eval y bad≠0 →
      (y ∈ closure (flaggedRange F g) ↔ y ∈ flaggedRange F g) := by
  classical
  choose P hP roots using fun i : Fin n => graph_relation F (MvPolynomial.X i)
  obtain ⟨Q,hQ,good⟩ := guard_relation F g
  let bad := Q.coeff 0 * ∏ i, (P i).leadingCoeff
  refine ⟨bad,mul_ne_zero hQ (Finset.prod_ne_zero_iff.mpr
    fun i _ => leadingCoeff_ne_zero.mpr (hP i)),?_⟩
  intro y ok
  have nv : MvPolynomial.eval y (Q.coeff 0)≠0 ∧ ∀ i, MvPolynomial.eval y (P i).leadingCoeff≠0 := by
    change MvPolynomial.eval y (Q.coeff 0 * ∏ i, (P i).leadingCoeff)≠0 at ok
    rw [map_mul,map_prod,mul_ne_zero_iff,Finset.prod_ne_zero_iff] at ok
    simpa using ok
  refine ⟨?_,fun h=>subset_closure h⟩
  intro hy
  obtain ⟨Y,mem,tend⟩ := mem_closure_iff_seq_limit.mp hy
  choose Xs hx ex using mem
  have ev (i : Fin n) : ∀ᶠ k in atTop, ‖Xs k i‖₊ ≤ rootBound (P i) y+1 := by
    have lead := MvPolynomial.continuous_eval (P i).leadingCoeff
    have nz : ∀ᶠ k in atTop, MvPolynomial.eval (Y k) (P i).leadingCoeff≠0 :=
      ((lead.tendsto y).comp tend).eventually_ne (nv.2 i)
    have b := (rootBound_cont (P i) y (nv.2 i)).tendsto.comp tend
    have upper : ∀ᶠ k in atTop, rootBound (P i) (Y k) < rootBound (P i) y+1 :=
      b.eventually_lt_const (lt_add_of_pos_right _ (by norm_num : (0:ℝ≥0)<1))
    filter_upwards [nz,upper] with k hk hb
    apply (coord_bound _ _ _ hk ?_).trans hb.le
    rw [← ex k]; simpa using roots i (Xs k)
  let bound (i : Fin n) : ℝ := ((rootBound (P i) y+1 : ℝ≥0) : ℝ)
  let K := Set.pi Set.univ (fun i=>Set.Icc (-bound i) (bound i))
  have compact : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  have event : ∀ᶠ k in atTop, Xs k ∈ K := by
    filter_upwards [eventually_all.mpr ev] with k hk
    intro i _
    exact abs_le.mp (show |Xs k i| ≤ bound i from hk i)
  obtain ⟨a,_,φ,mono,con⟩ := compact.tendsto_subseq' event.frequently
  have cF : Continuous (polyMap F) := continuous_pi fun i=>MvPolynomial.continuous_eval _
  have eq : polyMap F a=y := by
    apply tendsto_nhds_unique ((cF.tendsto a).comp con)
    simpa only [Function.comp_def,ex] using tend.comp mono.tendsto_atTop
  let pair (x : Vec n) : Vec (n+1) := Fin.cons (MvPolynomial.eval x g) (polyMap F x)
  have pairCont : Continuous pair := by
    apply continuous_pi
    intro i; refine Fin.cases ?_ (fun j=>?_) i
    · simpa [pair] using MvPolynomial.continuous_eval g
    · simpa [pair,polyMap] using MvPolynomial.continuous_eval (F _)
  let relation := (MvPolynomial.finSuccEquiv ℝ n).symm Q
  have tr : ∀ x : Vec n, MvPolynomial.eval (pair x) relation =
      (Q.map (MvPolynomial.eval (polyMap F x))).eval (MvPolynomial.eval x g) := by
    intro x
    dsimp only [pair,relation]; rw [MvPolynomial.eval_eq_eval_mv_eval',AlgEquiv.apply_symm_apply]
  have closed : IsClosed {x : Vec n | MvPolynomial.eval (pair x) relation=0} :=
    isClosed_eq ((MvPolynomial.continuous_eval relation).comp pairCont) continuous_const
  have ha := closed.mem_of_tendsto con (Eventually.of_forall (fun k => by
    change MvPolynomial.eval (pair (Xs (φ k))) relation = 0
    rw [tr]; exact good _ (hx _)))
  refine ⟨a,?_,eq⟩
  intro zero
  change MvPolynomial.eval (pair a) relation=0 at ha
  rw [tr,zero,← coeff_zero_eq_eval_zero,coeff_map,eq] at ha
  exact nv.1 ha

open Degree32BLinear
open private MultiplicationBudget.Degree32BLinear.reg_guard_ne
  MultiplicationBudget.Degree32BLinear.wire_heads from MatrixCertificates.Degree32BLinear

/-- Source coordinates 0 through 16 are the prefix, followed by the fourteen
echelon readout weights in descending order. -/
private def prefixPoint (z : Vec 31) : BPoint :=
  ⟨z 0,z 1,z 2,z 3,z 4,z 5,z 6,z 7,z 8,z 9,z 10,z 11,z 12,z 13,z 14,z 15,z 16⟩

private def lo {K : Type*} [CommRing K] (a b e f : K) : K[X] := C a+C b*X+C e*X^2+C f*X^4

private def octic {K : Type*} [CommRing K] (z : Fin 31→K) : K[X] :=
  (X^8+C (z 0)*X^6+C (z 1)*X^5+C (z 2)*X^3)+lo (z 5) (z 6) (z 7) (z 8)

private def twelfth {K : Type*} [CommRing K] (z : Fin 31→K) : K[X] :=
  X^12+C (z 0+z 3)*X^10+C (z 1+z 4)*X^9+C (z 9)*X^8+
  C (z 2+z 0*z 4+z 1*z 3)*X^7+C (z 10)*X^6+C (z 11)*X^5+C (z 13)*X^3+
  lo (z 16) (z 15) (z 14) (z 12)

private def basis {K : Type*} [CommRing K] (c d : K[X]) : List K[X] :=
  [d*(c*c),d*(c*X^4),d*(c*X^2),d*(c*X),d*c,d*X^4,d*X^2,d*X,d,c,X^4,X^2,Polynomial.X,1]

private def readout {K : Type*} [CommRing K] (z : Fin 31→K) : K[X] :=
  let c := octic z
  let d := twelfth z
  c*d^2+Normal.linearPart (basis c d) (List.ofFn (fun i : Fin 14 => z (Fin.natAdd 17 i)))

private def emitGuard {K : Type*} [CommRing K] (z : Fin 31→K) :=
  guardValue (octic z) (twelfth z) (readout z)

private theorem map_linear {K L : Type*} [CommRing K] [CommRing L] (φ : K→+*L)
    (fs : List K[X]) (w : List K) : (Normal.linearPart fs w).map φ =
      Normal.linearPart (fs.map (fun f => f.map φ)) (w.map φ) := by
  induction fs generalizing w with
  | nil => cases w <;> simp [Normal.linearPart]
  | cons f fs ih => cases w <;> simp [Normal.linearPart,smul_eq_C_mul,ih]

private theorem map_octic {K L : Type*} [CommRing K] [CommRing L] (φ : K→+*L) (z : Fin 31→K) :
    (octic z).map φ = octic (φ ∘ z) := by simp [octic,lo]

private theorem map_twelfth {K L : Type*} [CommRing K] [CommRing L] (φ : K→+*L) (z : Fin 31→K) :
    (twelfth z).map φ = twelfth (φ ∘ z) := by simp [twelfth,lo]

private theorem map_readout {K L : Type*} [CommRing K] [CommRing L] (φ : K→+*L) (z : Fin 31→K) :
    (readout z).map φ = readout (φ ∘ z) := by
  simp [readout,map_linear,basis,map_octic,map_twelfth,Function.comp_def]

private theorem map_guard {K L : Type*} [CommRing K] [CommRing L] (φ : K→+*L) (z : Fin 31→K) :
    φ (emitGuard z)=emitGuard (φ ∘ z) := by
  unfold emitGuard
  rw [← map_readout,← map_octic,← map_twelfth]
  simp only [guardValue,coeff_map,map_add,map_mul,map_sub,map_ofNat,
    ← Polynomial.map_pow,← Polynomial.map_mul,← Polynomial.map_add,← Polynomial.map_sub,
    ← map_C,← map_X φ,coeff_map]

private def rows (i : Fin 31) : Poly 31 := (readout (fun j=>MvPolynomial.X j : Fin 31→Poly 31)).coeff i
private def guard : Poly 31 := emitGuard (fun j=>MvPolynomial.X j : Fin 31→Poly 31)

private theorem eval_rows (z : Vec 31) (i : Fin 31) :
    MvPolynomial.eval z (rows i)=(readout z).coeff i := by
  unfold rows
  rw [← coeff_map, map_readout]
  simp [Function.comp_def]

private theorem eval_guard (z : Vec 31) : MvPolynomial.eval z guard=emitGuard z := by
  rw [guard,map_guard]
  simp [Function.comp_def]

private theorem image_regular_iff (p : ℝ[X]) :
    (∃ z : Vec 31, emitGuard z≠0 ∧ p=readout z) ↔ RegularEffective p := by
  constructor
  · rintro ⟨z,nz,rfl⟩
    let b := prefixPoint z
    have g : StrongAt b (readout z) := (MultiplicationBudget.Degree32BLinear.reg_guard_ne ..).mp nz
    obtain ⟨⟨cm,dc,_⟩,⟨dm,dd,_⟩⟩ := b.topPair
    refine ⟨b,g,(bModel_iff _ _ _ cm dm dc dd).mpr ?_⟩
    exact ⟨_,List.length_ofFn,rfl⟩
  · rintro ⟨b,g,zero⟩
    obtain ⟨⟨cm,dc,_⟩,⟨dm,dd,_⟩⟩ := b.topPair
    obtain ⟨ws,len,rep⟩ := (bModel_iff p b.c b.d cm dm dc dd).mp zero
    obtain ⟨W,hW⟩ : ∃ f : Fin 14→ℝ, List.ofFn f=ws := by
      rw [← len]; exact ⟨ws.get,List.ofFn_get _⟩
    let pre : Fin 17→ℝ := ![b.u,b.v,b.w,b.s,b.t,b.b₀,b.b₁,b.b₂,b.b₄,
      b.d₈,b.d₆,b.d₅,b.d₄,b.d₃,b.d₂,b.d₁,b.d₀]
    let z : Vec 31 := Fin.append pre W
    have cz : octic z=b.c := rfl
    have dz : twelfth z=b.d := rfl
    have wz : (fun i : Fin 14 => z (Fin.natAdd 17 i)) = W := by
      funext i; exact Fin.addCases_right ..
    have read : p=readout z := by
      unfold readout
      rw [cz,dz,wz,hW]; exact rep
    exact ⟨z,by simpa only [emitGuard,cz,dz,←read] using (MultiplicationBudget.Degree32BLinear.reg_guard_ne b p).mpr g,read⟩

def targetCoordinates (p : ℝ[X]) : Vec 31 := fun i=>p.coeff i

private theorem low_image (v : Vec 31) :
    v∈flaggedRange rows guard ↔ ∃ p : ℝ[X], RegularEffective p ∧ v=targetCoordinates p := by
  constructor
  · rintro ⟨z,nz,rfl⟩
    exact ⟨readout z,(image_regular_iff _).mp ⟨z,(eval_guard z) ▸ nz,rfl⟩,funext (eval_rows z)⟩
  · rintro ⟨p,good,rfl⟩
    obtain ⟨z,nz,rfl⟩ := (image_regular_iff _).mpr good
    exact ⟨z,by rwa [Set.mem_setOf_eq,eval_guard],funext (eval_rows z)⟩

private theorem regular_normal (p : ℝ[X]) (h : RegularEffective p) :
    p.natDegree≤32 ∧ p.coeff 32=1 ∧ p.coeff 31=0 := by
  obtain ⟨b,good,zero⟩ := h
  obtain ⟨z,eq,_,_,one,center⟩ := wire_of_peel_zero p b.u b.v b.w b.s b.t b.b₀ b.b₁ b.b₂ b.b₄ b.d₈
    b.d₆ b.d₅ b.d₄ b.d₃ b.d₂ b.d₁ b.d₀ good.1 zero
  have ⟨top,second⟩ := MultiplicationBudget.Degree32BLinear.wire_heads z
  rw [eq]
  exact ⟨Rank32.wire_degree _ _,top.trans one,by simpa only [center,mul_zero] using second⟩

private theorem low_injective {p q : ℝ[X]} (dp : p.natDegree≤32) (cp : p.coeff 32=1) (sp : p.coeff 31=0)
    (dq : q.natDegree≤32) (cq : q.coeff 32=1) (sq : q.coeff 31=0)
    (e : targetCoordinates p=targetCoordinates q) : p=q := by
  ext i
  by_cases hi : i<31
  · exact congrFun e ⟨i,hi⟩
  by_cases h31 : i=31
  · subst i; rw [sp,sq]
  by_cases h32 : i=32
  · subst i; rw [cp,cq]
  rw [coeff_eq_zero_of_natDegree_lt (dp.trans_lt (by omega)),coeff_eq_zero_of_natDegree_lt (dq.trans_lt (by omega))]

private def restrictCoeffs (v : Vec 33) (i : Fin 31) : ℝ := v ⟨i.val,by omega⟩

private theorem restrict_six : restrictCoeffs '' sixBOutputs = flaggedRange rows guard := by
  ext v
  constructor
  · rintro ⟨y,⟨p,d,c,s,six,eq⟩,rfl⟩
    refine (low_image _).mpr ⟨p,(regular_effective_iff_six p d c s).mpr six,?_⟩
    funext i
    exact eq ⟨i.val,by omega⟩
  · intro mem
    obtain ⟨p,good,rfl⟩ := (low_image _).mp mem
    have ⟨d,c,s⟩ := regular_normal p good
    exact ⟨fun i => p.coeff i,⟨p,d,c,s,(regular_effective_iff_six p d c s).mp good,fun _ => rfl⟩,rfl⟩

private def centeredPoly (v : Vec 31) : ℝ[X] := X^32 + ∑ i : Fin 31, C (v i)*X^i.val

private theorem centeredPoly_coeff (v : Vec 31) (i : ℕ) :
    (centeredPoly v).coeff i = if h : i<31 then v ⟨i,h⟩ else if i=32 then 1 else 0 := by
  rw [centeredPoly,coeff_add,finset_sum_coeff,coeff_X_pow]
  simp only [coeff_C_mul_X_pow]
  by_cases h : i<31
  · let j : Fin 31 := ⟨i,h⟩
    rw [Finset.sum_eq_single j]
    · simp [j,h,show i≠32 by omega]
    · intro b _ ne
      simp [show i≠b.val from fun eq=>ne (Fin.ext eq.symm)]
    · simp
  · rw [Finset.sum_eq_zero (fun j _ => by
        simp [show i≠j.val from fun eq=>h (eq.symm ▸ j.isLt)])]
    simp [h]

private theorem centeredPoly_data (v : Vec 31) : (centeredPoly v).natDegree≤32 ∧
    (centeredPoly v).coeff 32=1 ∧ (centeredPoly v).coeff 31=0 ∧ targetCoordinates (centeredPoly v)=v := by
  refine ⟨natDegree_le_iff_coeff_eq_zero.mpr (fun i hi=>?_),?_,?_,?_⟩
  · simp [centeredPoly_coeff,show ¬i<31 by omega,show i≠32 by omega]
  · norm_num [centeredPoly_coeff]
  · norm_num [centeredPoly_coeff]
  · funext i; simp [targetCoordinates,centeredPoly_coeff]

private theorem principal_dense (P : Poly 31) (ne : P≠0) :
    Dense {v : Vec 31 | MvPolynomial.eval v P≠0} := by
  intro x
  by_contra miss
  apply ne
  apply Dimension.zero_of_vanish_on_open _ isClosed_closure.isOpen_compl ⟨x,miss⟩
  intro v outside; by_contra nz
  exact outside (subset_closure (show v ∈ {z : Vec 31 | MvPolynomial.eval z P≠0} from nz))

/-- On a nonempty principal open of the 31-dimensional centered monic
target space, B-closure membership is exact regular six-coordinate
representability. The polynomial is existential. -/
theorem generic_exact_B :
    ∃ bad : Poly 31, bad≠0 ∧ (∃ v : Vec 31, MvPolynomial.eval v bad≠0) ∧
      ∀ p : ℝ[X], p.natDegree≤32 → p.coeff 32=1 → p.coeff 31=0 →
      MvPolynomial.eval (targetCoordinates p) bad≠0 →
      ((fun i : Fin 33 => p.coeff i) ∈ closure centeredBOutputs ↔
        ∃ f : SixCoordinates, SixAccepts p f) := by
  obtain ⟨bad,ne,exactAt⟩ := generic_square_exact rows guard
  refine ⟨bad,ne,?_,?_⟩
  · by_contra! h
    apply ne; apply MvPolynomial.funext
    intro x; rw [h,map_zero]
  · intro p hp cp sp openAt
    constructor
    · intro hit
      rw [← closure_sixBOutputs] at hit
      have cont : Continuous restrictCoeffs := continuous_pi fun _=>continuous_apply _
      have low : targetCoordinates p∈closure (flaggedRange rows guard) := by
        rw [←restrict_six]
        exact image_closure_subset_closure_image cont ⟨fun i : Fin 33=>p.coeff i,hit,rfl⟩
      obtain ⟨q,good,eq⟩ := (low_image _).mp ((exactAt _ openAt).mp low)
      obtain ⟨dq,cq,sq⟩ := regular_normal q good
      obtain rfl := low_injective hp cp sp dq cq sq eq
      exact (regular_effective_iff_six _ hp cp sp).mp good
    · intro six
      rw [←closure_sixBOutputs]
      exact subset_closure ⟨p,hp,cp,sp,six,fun _=>rfl⟩

/-- Density of B throughout the centered target space is equivalent to exact
solvability of the regular six equations on one polynomial principal open. -/
theorem centered_B_dense_iff_principal_six :
    (∀ p : ℝ[X], p.natDegree≤32 → p.coeff 32=1 → p.coeff 31=0 →
      (fun i : Fin 33=>p.coeff i) ∈ closure centeredBOutputs) ↔
    ∃ bad : Poly 31, bad≠0 ∧ ∀ p : ℝ[X], p.natDegree≤32 → p.coeff 32=1 → p.coeff 31=0 →
      MvPolynomial.eval (targetCoordinates p) bad≠0 → ∃ f : SixCoordinates, SixAccepts p f := by
  constructor
  · intro den
    obtain ⟨bad,ne,_,exactAt⟩ := generic_exact_B
    exact ⟨bad,ne,fun p d c s h => (exactAt p d c s h).mp (den p d c s)⟩
  · rintro ⟨bad,ne,solv⟩ p dp cp sp
    let chart (v : Vec 31) (i : Fin 33) := (centeredPoly v).coeff i
    have cont : Continuous chart := by
      apply continuous_pi; intro i
      dsimp only [chart]; simp_rw [centeredPoly_coeff]
      by_cases h : i.val<31 <;> simp [h] <;> fun_prop
    let U := {v : Vec 31 | MvPolynomial.eval v bad≠0}
    have incl : chart '' U ⊆ sixBOutputs := by
      rintro _ ⟨v,h,rfl⟩
      obtain ⟨d,c,s,orig⟩ := centeredPoly_data v
      exact ⟨centeredPoly v,d,c,s,solv _ d c s (by rw [orig]; exact h),fun _=>rfl⟩
    have ⟨d,c,s,e⟩ := centeredPoly_data (targetCoordinates p)
    have eq := low_injective d c s dp cp sp e
    rw [←closure_sixBOutputs]
    apply closure_mono incl
    apply image_closure_subset_closure_image cont
    exact ⟨targetCoordinates p,principal_dense bad ne _,by simp [chart,eq]⟩

#print axioms centered_B_dense_iff_principal_six
#print axioms generic_exact_B
end
end MultiplicationBudget.Degree32BGeneric