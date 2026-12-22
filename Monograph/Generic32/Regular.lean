module

public import Generic32.Recovery

@[expose] public section

namespace MultiplicationBudget.Degree32BLinear
open Polynomial MultiplicationBudget.Normal
set_option maxHeartbeats 3000000
noncomputable section

/-! ### Reconstruction of every regular witness -/

@[ext] theorem BPoint.ext_all {x y : BPoint} (u:x.u=y.u) (v:x.v=y.v) (w:x.w=y.w)
    (s:x.s=y.s) (t:x.t=y.t) (b₀:x.b₀=y.b₀) (b₁:x.b₁=y.b₁) (b₂:x.b₂=y.b₂) (b₄:x.b₄=y.b₄)
    (d₈:x.d₈=y.d₈) (d₆:x.d₆=y.d₆) (d₅:x.d₅=y.d₅) (d₄:x.d₄=y.d₄) (d₃:x.d₃=y.d₃)
    (d₂:x.d₂=y.d₂) (d₁:x.d₁=y.d₁) (d₀:x.d₀=y.d₀) : x=y := by cases x; cases y; simp_all

theorem upper_rebuild (x : BPoint) (p : ℝ[X]) (b0:x.b₀=0) (b1:x.b₁=0)
    (d2:x.d₂=0) (d1:x.d₁=0) (d0:x.d₀=0) (h : Clear x p [23,25,26,27,29,30]) :
    solveUpper p x.free=x := by
  let a := {x with d₆:=0,d₅:=0,d₃:=0}
  let b := a.add6 x.d₆
  let c := b.add5 x.d₅
  have eq : c.add3 x.d₃=x := by apply BPoint.ext_all <;> simp [a,b,c,BPoint.add3,BPoint.add5,BPoint.add6]
  have hz (i) (hi : i ∈ [23,25,26,27,29,30]) := h i hi
  obtain ⟨h30,h29,h27⟩ := upper_heads x p
  have s : (p.coeff 30-x.u)/2-x.u=x.s := by linarith only [h30,hz 30 (by decide)]
  have t : (p.coeff 29-x.v)/2-x.v=x.t := by linarith only [h29,hz 29 (by decide)]
  have du : (p.coeff 30-x.u)/2=x.u+x.s := by linarith only [s]
  have dv : (p.coeff 29-x.v)/2=x.v+x.t := by linarith only [t]
  have w : (p.coeff 27-4*(x.u*(x.v+x.t)+x.v*(x.u+x.s))+4*x.u*x.v-2*(x.u+x.s)*(x.v+x.t))/3=x.w := by
    linarith only [h27,hz 27 (by decide)]
  have start : startPoint p x.free=a := by
    apply BPoint.ext_all <;> dsimp only [startPoint,BPoint.free,a] <;> first | assumption | (symm; assumption) | (rw [du,dv]; exact w)
  have ⟨higher3,h3⟩ := step3 c p x.d₃
  have ⟨higher5,h5⟩ := step5 b p x.d₅
  have ⟨_,h6⟩ := step6 a p x.d₆
  change (b.rem p).coeff 26=_ at h6
  change (c.rem p).coeff 25=_ at h5
  rw [eq,hz 23 (by decide)] at h3
  have z25 : (c.rem p).coeff 25=0 := by rw [← higher3 25 (by decide),eq,hz 25 (by decide)]
  have z26 : (b.rem p).coeff 26=0 := by rw [← higher5 26 (by decide),← higher3 26 (by decide),eq,hz 26 (by decide)]
  rw [z25] at h5; rw [z26] at h6
  dsimp only [solveUpper]
  rw [start,show (a.rem p).coeff 26/2=x.d₆ by linarith only [h6]]
  change (b.add5 ((b.rem p).coeff 25/2)).add3 _=_
  rw [show (b.rem p).coeff 25/2=x.d₅ by linarith only [h5]]
  change c.add3 ((c.rem p).coeff 23/2)=_
  rw [show (c.rem p).coeff 23/2=x.d₃ by linarith only [h3],eq]

theorem coeffA_low (x y : BPoint) (p U : ℝ[X]) (b : ℝ) (du : U.natDegree ≤ 2)
    (cy : y.c=x.c+C b) (dy : y.d=x.d+U) : y.coeffA p=x.coeffA p := by
  have dc := y.topPair.1.deg
  have dd := x.topPair.2.deg
  have id : y.c*y.d^2-x.c*x.d^2=C b*x.d^2+2*y.c*x.d*U+y.c*U^2 := by rw [cy,dy]; ring
  have bound : (y.c*y.d^2-x.c*x.d^2).natDegree<28 := by rw [id]; compute_degree; omega
  have top := coeff_eq_zero_of_natDegree_lt bound
  rw [coeff_sub,sub_eq_zero] at top
  simp only [BPoint.coeffA,coeff_sub,top]

theorem middle_invariants (x : BPoint) (p : ℝ[X]) (b e₂ e₁ : ℝ) :
    let y:=x.middle b e₂ e₁
    y.delta=x.delta ∧ y.e.coeff 6=x.e.coeff 6 ∧ y.lambda=x.lambda ∧ y.coeffA p=x.coeffA p := by
  let y:=x.middle b e₂ e₁
  refine ⟨rfl,?_,?_,?_⟩
  · rw [BPoint.eSix,BPoint.eSix]; rfl
  · simp only [BPoint.lambda,BPoint.eThree,BPoint.eFive,BPoint.eSix,BPoint.q,BPoint.middle]
  · apply coeffA_low x y p (C e₂*X^2+C e₁*X) b (by compute_degree!)
    · dsimp only [y,BPoint.middle,BPoint.c,low]; simp only [map_add]; abel
    · dsimp only [y,BPoint.middle,BPoint.d,twelve,low]; simp only [map_add]; ring

theorem constant_invariants (x : BPoint) (p : ℝ[X]) (h : ℝ) :
    let y:=x.shiftConstant h
    y.delta=x.delta ∧ y.e.coeff 6=x.e.coeff 6 ∧ y.lambda=x.lambda ∧ y.coeffA p=x.coeffA p := by
  let y:=x.shiftConstant h
  refine ⟨rfl,?_,?_,?_⟩
  · rw [BPoint.eSix,BPoint.eSix]; rfl
  · simp only [BPoint.lambda,BPoint.eThree,BPoint.eFive,BPoint.eSix,BPoint.q,BPoint.shiftConstant]
  · apply coeffA_low x y p (C h) 0 (by simp) (by simp [y,BPoint.shiftConstant,BPoint.c])
    dsimp only [y,BPoint.shiftConstant,BPoint.d,twelve,low]; simp only [map_add]; abel

theorem solveMiddle_inv (p : ℝ[X]) (x : BPoint) :
    let y:=solveMiddle p x
    y.delta=x.delta ∧ y.e.coeff 6=x.e.coeff 6 ∧ y.lambda=x.lambda ∧ y.coeffA p=x.coeffA p :=
  middle_invariants x p _ _ _

theorem solve11_inv (p : ℝ[X]) (x : BPoint) :
    let y:=solve11 p x
    y.delta=x.delta ∧ y.e.coeff 6=x.e.coeff 6 ∧ y.lambda=x.lambda ∧ y.coeffA p=x.coeffA p :=
  constant_invariants x p _

theorem accepted_strong (p : ℝ[X]) (f : SixCoordinates) (h : SixAccepts p f) :
    StrongAt (sixPoint p f) p := by
  let a := solveUpper p f
  let b := solve19 p a
  let c := solveMiddle p b
  obtain ⟨ht,hl,ha,hd,hc,_⟩ := h
  obtain ⟨zd,ze,zl,za⟩ := solve11_inv p c
  obtain ⟨_,ce,cl,_⟩ := solveMiddle_inv p b
  have be : b.e.coeff 6=a.e.coeff 6 := by simp only [BPoint.eSix]; rfl
  unfold StrongAt sixPoint
  change (solve11 p c).delta≠0 ∧ (solve11 p c).e.coeff 6≠0 ∧ (solve11 p c).lambda≠0 ∧ (solve11 p c).coeffA p≠0
  rw [zd,ze,zl,za,ce,cl,be]; exact ⟨hd,ht,hl,hc⟩

theorem recovers_witness (x : BPoint) (p : ℝ[X]) (strong : StrongAt x p) (hit : x.rem p=0) :
    SixAccepts p x.free ∧ sixPoint p x.free=x := by
  let b := {x with b₀:=0,d₂:=0,d₁:=0,d₀:=0}
  let a := {b with b₁:=0,d₅:=b.d₅+b.b₁/2,d₃:=b.d₃+b.s*b.b₁/2}
  let c := b.middle x.b₀ x.d₂ x.d₁
  have xb : a.addC1 x.b₁=b := by apply BPoint.ext_all <;> simp [a,b,BPoint.addC1]
  have endEq : c.shiftConstant x.d₀=x := by apply BPoint.ext_all <;> simp [c,b,BPoint.middle,BPoint.shiftConstant]
  have ⟨xs,xt,xl,xa⟩ := strong
  have ⟨cd,ct,cl,ca⟩ := constant_invariants c p x.d₀
  rw [endEq] at cd ct cl ca
  have ⟨bd,bt,bl,ba⟩ := middle_invariants b p x.b₀ x.d₂ x.d₁
  change c.delta=b.delta at bd
  change c.e.coeff 6=b.e.coeff 6 at bt
  change c.lambda=b.lambda at bl
  change c.coeffA p=b.coeffA p at ba
  have at6 : a.e.coeff 6=b.e.coeff 6 := by simp only [BPoint.eSix]; rfl
  have ha : a.e.coeff 6≠0 := by rwa [at6,← bt,← ct]
  have hb : b.lambda≠0 := by rwa [← bl,← cl]
  have hw : b.coeffA p≠0 := by rwa [← ba,← ca]
  have hcd : c.delta≠0 := cd ▸ xs
  have hca : c.coeffA p≠0 := ca ▸ xa
  have ⟨above11,row11⟩ := constant_rows c p x.d₀
  rw [endEq,hit] at above11 row11
  have cz (i : ℕ) (hi : 11 < i) : (c.rem p).coeff i=0 := (above11 _ hi).symm.trans (coeff_zero _)
  have ⟨above18,r18,r17,r15⟩ := middle_rows b p x.b₀ x.d₂ x.d₁
  change ∀ j : ℕ, 18 < j → (c.rem p).coeff j=(b.rem p).coeff j at above18
  have bz (i : ℕ) (hi : 18 < i) : (b.rem p).coeff i=0 := (above18 _ hi).symm.trans (cz i (by omega))
  have ⟨above19,r19⟩ := stepC a p x.b₁
  rw [xb] at above19 r19
  have aclear : Clear a p [23,25,26,27,29,30] := by
    intro i hi
    have big : 19 < i := (show ∀ j∈[23,25,26,27,29,30], 19 < j by decide) i hi
    exact (above19 _ big).symm.trans (bz _ (by omega))
  have upper : solveUpper p x.free=a := upper_rebuild a p rfl rfl rfl rfl rfl aclear
  have seed : solve19 p a=b := by
    unfold solve19
    rw [show (a.rem p).coeff 19/a.e.coeff 6=x.b₁ by
      apply (div_eq_iff ha).mpr
      rw [bz 19 (by decide)] at r19; linarith only [r19],xb]
  have rmid : solveMiddle p b=c := by
    rw [show (b.middle x.b₀ x.d₂ x.d₁).rem p=c.rem p by rfl,cz _ (by decide)] at r18 r17 r15
    have vals := (affine_rows_iff (b.coeffA p) (b.e.coeff 6) (b.e.coeff 5) (b.e.coeff 3)
      (b.u+b.s) (b.v+b.t) b.u b.v x.b₀ x.d₂ x.d₁ ((b.rem p).coeff 18) ((b.rem p).coeff 17)
      ((b.rem p).coeff 15) hw (lambda_formula b ▸ hb)).mp
      ⟨by linarith only [r18],by linarith only [r17],by linarith only [r15]⟩
    rw [←lambda_formula] at vals
    obtain ⟨v0,v2,v1⟩ := vals
    dsimp only [solveMiddle]
    rw [←v0,←v2,←v1]
  have final : solve11 p c=x := by
    unfold solve11
    rw [coeff_zero,eq_comm,sub_eq_zero] at row11
    rw [show (c.rem p).coeff 11/(c.coeffA p*c.delta)=x.d₀ from
      ((constant_recovery _ _ _ _ hca hcd).mp row11).symm,endEq]
  constructor
  · dsimp only [SixAccepts]
    rw [upper,seed,rmid,final]
    exact ⟨ha,hb,hw,hcd,hca,fun j _ => by rw [hit,coeff_zero]⟩
  · unfold sixPoint; rw [upper,seed,rmid,final]

/-! ### Pointwise equivalence on the projected regular stratum -/

/-- Polynomial in the actual source weights, over any commutative ring.
The octic and degree-twelve polynomials here use exactly the raw wire's
registers, before any inverse has been performed. -/
def registerPair {K : Type*} [CommRing K] (z : Fin 35 → K) : K[X] × K[X] :=
  let a : K[X] := X*X
  let b := (a+C (z 0)*X)*(a+C (z 1)*X)
  let g := (b+C (z 2)*X+C (z 3)*a)*(b+C (z 4)*X+C (z 5)*a)
  let d := (b+C (z 6)*X+C (z 7)*a)*(g+C (z 8)*X+C (z 9)*a+C (z 10)*b)
  (g+C (z 11)*X+C (z 12)*a+C (z 13)*b+C (z 26),
   d+C (z 18)*X+C (z 19)*a+C (z 20)*b+C (z 21)*g+C (z 33))

def guardValue {K : Type*} [CommRing K] (c d p : K[X]) : K :=
  let u := c.coeff 6
  let v := c.coeff 5
  let s := d.coeff 10-u
  let t := d.coeff 9-v
  let q := d.coeff 8-c.coeff 4-u*s
  let E := d-c*(X^4+C s*X^2+C t*X+C q)
  let delta := c.coeff 3-u*t-v*s+2*s*t
  let lambda := E.coeff 3+(s-u)*E.coeff 5+(t-v)*E.coeff 6
  delta*E.coeff 6*lambda*(p-c*d^2).coeff 28

def sourceGuard {K : Type*} [CommRing K] (z : Fin 35 → K) : K :=
  guardValue (registerPair z).1 (registerPair z).2 (Rank32.wire .product20 (fun i=>C (z i)) X)

private theorem reg_guard (x : BPoint) (p : ℝ[X]) :
    guardValue x.c x.d p = x.delta*x.e.coeff 6*x.lambda*x.coeffA p := by
  obtain ⟨_,_,c6,c5⟩ := x.ctable
  obtain ⟨_,_,d10,d9⟩ := x.dtable
  have c4 : x.c.coeff 4=x.b₄ := by simp only [BPoint.c,oct,low,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C]; norm_num
  have c3 : x.c.coeff 3=x.w := by simp only [BPoint.c,oct,low,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C]; norm_num
  have d8 : x.d.coeff 8=x.d₈ := by simp only [BPoint.d,twelve,low,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C]; norm_num
  simp only [guardValue,c6,c5,d10,d9,c4,c3,d8,add_sub_cancel_left]
  rfl

private theorem reg_guard_ne (x : BPoint) (p : ℝ[X]) : guardValue x.c x.d p≠0 ↔ StrongAt x p := by
  rw [reg_guard]
  simp [StrongAt,and_assoc]

/-- The extra inverse guards are predicates of a source, projected to
targets by existential quantification. -/
def RegularProduct20 (p : ℝ[X]) : Prop :=
  ∃ z : Fin 35 → ℝ, p=Rank32.wire .product20 (fun i=>C (z i)) X ∧ sourceGuard z≠0

theorem regular_product20_iff_six (p : ℝ[X]) (hp : p.natDegree≤32) (hm : p.coeff 32=1) (hc : p.coeff 31=0) :
    RegularProduct20 p ↔ ∃ f : SixCoordinates, SixAccepts p f := by
  constructor
  · rintro ⟨z,eq,good⟩
    obtain ⟨a,b⟩ := wire_heads z
    rw [← eq] at a b
    have one := a.symm.trans hm
    rw [one,one_mul,hc] at b
    obtain ⟨u,v,w,s,t,b₀,b₁,b₂,b₄,d₈,d₆,d₅,d₄,d₃,d₂,d₁,d₀,Ceq,Deq⟩ :=
      wire_prefix_coordinates z (by linarith only [b])
    let x : BPoint := ⟨u,v,w,s,t,b₀,b₁,b₂,b₄,d₈,d₆,d₅,d₄,d₃,d₂,d₁,d₀⟩
    change wireC z=x.c at Ceq
    change wireD z=x.d at Deq
    change guardValue (wireC z) (wireD z) _ ≠ 0 at good
    rw [← eq,Ceq,Deq] at good
    have ⟨ch,dh⟩ := x.topPair
    have hit : x.rem p=0 := by
      apply (bModel_iff p _ _ ch.monic dh.monic ch.deg dh.deg).mpr
      rw [← Ceq,← Deq,eq]
      exact product20_centered z (eq ▸ hm) (eq ▸ hc)
    exact ⟨x.free,(recovers_witness x p ((reg_guard_ne ..).mp good) hit).1⟩
  · rintro ⟨f,accept⟩
    let x := sixPoint p f
    have good : StrongAt x p := accepted_strong _ _ accept
    have hit : x.rem p=0 := accepted_rem _ hp hm hc _ accept
    obtain ⟨z,eq,Ceq,Deq,_,_⟩ := wire_of_peel_zero p x.u x.v x.w x.s x.t x.b₀ x.b₁ x.b₂ x.b₄ x.d₈
      x.d₆ x.d₅ x.d₄ x.d₃ x.d₂ x.d₁ x.d₀ good.1 hit
    refine ⟨z,eq,?_⟩
    change guardValue (wireC z) (wireD z) _ ≠ 0
    change wireC z=x.c at Ceq
    change wireD z=x.d at Deq
    rw [Ceq,Deq,← eq]
    exact (reg_guard_ne x p).mpr good

/-- This is the projection of the regular stratum into the previously
verified Δ-only guarded effective model. -/
theorem effective_of_six (p : ℝ[X]) (hp : p.natDegree≤32) (hm : p.coeff 32=1) (hc : p.coeff 31=0)
    (h : ∃ f : SixCoordinates, SixAccepts p f) : GuardedEffective p := by
  obtain ⟨f,accept⟩ := h
  let x := sixPoint p f
  exact ⟨x.u,x.v,x.w,x.s,x.t,x.b₀,x.b₁,x.b₂,x.b₄,x.d₈,x.d₆,x.d₅,x.d₄,x.d₃,x.d₂,x.d₁,x.d₀,
    (accepted_strong p f accept).1,accepted_rem p hp hm hc f accept⟩

theorem map_wire_polys {K L : Type*} [CommRing K] [CommRing L] (φ : K→+*L) (z : Fin 35→K) :
    (Rank32.wire .product20 (fun i=>C (z i)) X).map φ =
    Rank32.wire .product20 (fun i=>C (φ (z i))) X := by
  simp only [Rank32.wire,Polynomial.map_add,Polynomial.map_mul,map_C,map_X]

theorem sourceGuard_map {K L : Type*} [CommRing K] [CommRing L] (φ : K→+*L) (z : Fin 35→K) :
    φ (sourceGuard z)=sourceGuard (fun i=>φ (z i)) := by
  let c := (registerPair z).1
  let d := (registerPair z).2
  let p := Rank32.wire .product20 (fun i=>C (z i)) X
  have cm : c.map φ = (registerPair (fun i=>φ (z i))).1 := by
    simp [registerPair,c,Polynomial.map_add,Polynomial.map_mul]
  have dm : d.map φ = (registerPair (fun i=>φ (z i))).2 := by
    simp [registerPair,d,Polynomial.map_add,Polynomial.map_mul]
  have pm := map_wire_polys φ z
  change φ (guardValue c d p)=guardValue _ _ _
  rw [← cm,← dm,← pm]
  simp only [guardValue,coeff_map,map_add,map_mul,map_sub,map_ofNat,
    ← Polynomial.map_pow,← Polynomial.map_mul,← Polynomial.map_add,← Polynomial.map_sub,
    ← map_C,← map_X φ,coeff_map]
  rfl

theorem exists_good_weights :
    ∃ z : Fin 35→ℝ, z 34=1 ∧ z 0+z 1=0 ∧ sourceGuard z≠0 := by
  let x : BPoint := ⟨0,0,1,0,0,0,0,0,0,0,1,0,0,1,0,0,0⟩
  let p := x.c*x.d^2+x.d*(x.c*x.c)
  have ch := x.topPair.1
  have dh := x.topPair.2
  have a : x.coeffA p=1 := by
    have top := dh.mul (ch.mul ch)
    change (x.c*x.d^2+x.d*(x.c*x.c)-x.c*x.d^2).coeff 28=1
    rw [add_sub_cancel_left,← show (x.d*(x.c*x.c)).natDegree=28 from top.deg,coeff_natDegree,top.monic.leadingCoeff]
  have nonzero : StrongAt x p := by
    norm_num [StrongAt,BPoint.delta,prefixDelta,BPoint.lambda,BPoint.eThree,BPoint.eFive,BPoint.eSix,
      BPoint.q,tSix,a,x]
  have hit : x.rem p=0 := by
    apply (bModel_iff p _ _ ch.monic dh.monic ch.deg dh.deg).mpr
    refine ⟨[1,0,0,0,0,0,0,0,0,0,0,0,0,0],rfl,?_⟩
    simp [bBasis,linearPart,p]
  obtain ⟨z,eq,Ceq,Deq,hm,hc⟩ := wire_of_peel_zero p x.u x.v x.w x.s x.t x.b₀ x.b₁ x.b₂ x.b₄ x.d₈
    x.d₆ x.d₅ x.d₄ x.d₃ x.d₂ x.d₁ x.d₀ nonzero.1 hit
  refine ⟨z,hm,hc,?_⟩
  change guardValue (wireC z) (wireD z) _≠0
  change wireC z=x.c at Ceq
  change wireD z=x.d at Deq
  rw [Ceq,Deq,← eq]
  exact (reg_guard_ne x p).mpr nonzero

end
end MultiplicationBudget.Degree32BLinear
