module

public import Generic32.Circuit

@[expose] public section

namespace MultiplicationBudget.Degree32BLinear
open Polynomial MultiplicationBudget.Normal
set_option maxHeartbeats 2000000
noncomputable section

structure Top (p : ℝ[X]) (n : ℕ) (r : ℝ) : Prop where
  monic : p.Monic
  deg : p.natDegree = n
  next : p.nextCoeff = r

theorem Top.mul {p q : ℝ[X]} {m n : ℕ} {r s : ℝ} (h : Top p m r) (j : Top q n s) :
    Top (p*q) (m+n) (r+s) :=
  ⟨h.monic.mul j.monic,by rw [natDegree_mul h.monic.ne_zero j.monic.ne_zero,h.deg,j.deg],
   by rw [h.monic.nextCoeff_mul j.monic,h.next,j.next]⟩

private theorem Top.small {p q : ℝ[X]} {n : ℕ} {r : ℝ} (h : Top p n r) (s : ℝ)
    (hq : q.natDegree < n-1) : Top (p+C s*q) n r := by
  have low := (natDegree_C_mul_le s q).trans_lt hq
  have lt : (C s*q).natDegree < p.natDegree := by rw [h.deg]; omega
  have d := (natDegree_add_eq_left_of_natDegree_lt lt).trans h.deg
  refine ⟨h.monic.add_of_left (degree_lt_degree lt),d,?_⟩
  have hn : 0 < n := by omega
  rw [nextCoeff_of_natDegree_pos (by omega),d,coeff_add,coeff_eq_zero_of_natDegree_lt low,add_zero]
  simpa only [nextCoeff_of_natDegree_pos (h.deg ▸ hn),h.deg] using h.next

private theorem top_quad (s : ℝ) : Top (X*X+C s*X) 2 s := by
  have l := (natDegree_C_mul_le s (X:ℝ[X])).trans_lt (show (X:ℝ[X]).natDegree<2 by simp)
  have d : ((X:ℝ[X])^2+C s*X).natDegree = 2 := by
    rw [natDegree_add_eq_left_of_natDegree_lt (by simpa only [natDegree_X_pow] using l), natDegree_X_pow]
  rw [← sq]
  refine ⟨(monic_X_pow 2).add_of_left (degree_lt_degree (by simpa only [natDegree_X_pow] using l)),d,?_⟩
  rw [nextCoeff_of_natDegree_pos (by omega),d]
  norm_num [coeff_add,coeff_X_pow,coeff_C_mul,coeff_X]

private theorem add_piece {p q : ℝ[X]} {j : ℕ} (h : p.coeff j = 0) (s : ℝ)
    (hq : q.natDegree < j) : (p+C s*q).coeff j = 0 := by
  simp [coeff_C_mul,h,coeff_eq_zero_of_natDegree_lt hq]

theorem wire_heads (z : Fin 35 → ℝ) :
    let p := Rank32.wire .product20 (fun i=>C (z i)) X
    p.coeff 32 = z 34 ∧ p.coeff 31 = z 34 * (8*(z 0+z 1)) := by
  let a : ℝ[X] := X*X
  let b := q4 z
  let g := q8 z
  let d := q12 z
  let e := (g+C (z 11)*X+C (z 12)*a+C (z 13)*b)*
    (d+C (z 14)*X+C (z 15)*a+C (z 16)*b+C (z 17)*g)
  let f := (d+C (z 18)*X+C (z 19)*a+C (z 20)*b+C (z 21)*g)*
    (e+C (z 22)*X+C (z 23)*a+C (z 24)*b+C (z 25)*g+C (z 26)*d)
  let v := z 0+z 1
  have dx : (X:ℝ[X]).natDegree=1 := natDegree_X
  have da : a.natDegree=2 := by simp [a,←sq]
  have B : Top b 4 v := (top_quad _).mul (top_quad _)
  have db := B.deg
  have G : Top g 8 (v+v) :=
    ((B.small (q:=X) _ (by omega)).small (q:=a) _ (by omega)).mul ((B.small (q:=X) _ (by omega)).small (q:=a) _ (by omega))
  have dg := G.deg
  have D : Top d 12 (v+(v+v)) :=
    ((B.small (q:=X) _ (by omega)).small (q:=a) _ (by omega)).mul (((G.small (q:=X) _ (by omega)).small (q:=a) _ (by omega)).small (q:=b) _ (by omega))
  have dd := D.deg
  have E : Top e 20 ((v+v)+(v+(v+v))) :=
    (((G.small (q:=X) _ (by omega)).small (q:=a) _ (by omega)).small (q:=b) _ (by omega)).mul
    ((((D.small _ (by omega)).small _ (by omega)).small _ (by omega)).small _ (by omega))
  have de := E.deg
  have F : Top f 32 ((v+(v+v))+((v+v)+(v+(v+v)))) :=
    ((((D.small _ (by omega)).small _ (by omega)).small _ (by omega)).small _ (by omega)).mul
    (((((E.small _ (by omega)).small _ (by omega)).small _ (by omega)).small _ (by omega)).small _ (by omega))
  have high : f.coeff 32 = 1 := by rw [← F.deg,coeff_natDegree,F.monic.leadingCoeff]
  have next : f.coeff 31 = 8*v := by
    have eq := F.next
    rw [nextCoeff_of_natDegree_pos (by have := F.deg; omega),F.deg] at eq
    change f.coeff 31 = _ at eq
    rw [eq]; ring
  let r := C (z 27)+C (z 28)*X+C (z 29)*a+C (z 30)*b+C (z 31)*g+C (z 32)*d+C (z 33)*e
  have vanish (i : ℕ) (hi : 20 < i) : r.coeff i = 0 := by
    change (_+C (z 33)*e).coeff i = 0
    repeat' apply add_piece _ _ (by omega)
    exact coeff_eq_zero_of_natDegree_lt (by simp; omega)
  change (r+C (z 34)*f).coeff 32 = _ ∧ (r+C (z 34)*f).coeff 31 = _
  simp [coeff_C_mul,vanish _ (by decide : 20<32),vanish _ (by decide : 20<31),high,next,v]

theorem product20_centered (z : Fin 35 → ℝ)
    (hm : (Rank32.wire .product20 (fun i=>C (z i)) X).coeff 32 = 1)
    (hc : (Rank32.wire .product20 (fun i=>C (z i)) X).coeff 31 = 0) :
    ∃ w : List ℝ, w.length = 14 ∧
      Rank32.wire .product20 (fun i => C (z i)) X =
        wireC z*(wireD z)^2 + linearPart (bBasis (wireC z) (wireD z)) w := by
  have ⟨h,j⟩ := wire_heads z
  have a : z 34 = 1 := h.symm.trans hm
  rw [a,one_mul,hc] at j
  exact product20_fourteen z a (by linarith only [j])

/-- The actual octic and degree-twelve registers satisfy the coefficient
constraint of the inverse, even where the inverse guard vanishes. -/
theorem wire_prefix_coordinates (z : Fin 35 → ℝ) (hz : z 0 + z 1 = 0) :
    ∃ u v w s t b₀ b₁ b₂ b₄ d₈ d₆ d₅ d₄ d₃ d₂ d₁ d₀ : ℝ,
    wireC z = oct u v w + low b₀ b₁ b₂ b₄ ∧
    wireD z = twelve u v w s t d₈ d₆ d₅ d₄ d₃ d₂ d₁ d₀ := by
  let m := z 0*z 1
  have hb : q4 z = X^4 + C m*X^2 := by
    dsimp only [q4,m]; rw [map_mul]
    have h : C (z 0)+C (z 1) = (0:ℝ[X]) := by rw [← map_add,hz,map_zero]
    linear_combination X^3*h
  let a := m+z 3
  let b := m+z 5
  let u := a+b
  let v := z 2+z 4
  let w := a*z 4+b*z 2
  let k := a*b
  let l := z 2*z 4
  have hg : q8 z = oct u v w + C k*X^4+C l*X^2 := by
    unfold q8; rw [hb]
    simp only [oct,u,v,w,k,l,map_add,map_mul,a,b]; ring
  let s := m+z 7
  let t := z 6
  let A := k+z 10
  let B := l+z 9+z 10*m
  let E := z 8
  have hD : q12 z = (oct u v w+C A*X^4+C B*X^2+C E*X)*(X^4+C s*X^2+C t*X) := by
    unfold q12; rw [hb,hg]
    simp only [A,B,E,s,t,map_add,map_mul]; ring
  let L := z 21
  let q := z 20+L*k
  let r := z 19+z 20*m+L*l
  refine ⟨u,v,w,s,t,z 26,z 11,l+z 12+z 13*m,k+z 13,
    A+u*s+L,v*t+A*s+B+L*u,w*s+A*t+E+L*v,w*t+B*s+q,
    B*t+E*s+L*w,E*t+r,z 18,z 33,?_,?_⟩
  · unfold wireC; rw [hb,hg]; simp only [low,map_add,map_mul]; ring
  · rw [← prefix_expansion]
    unfold wireD; rw [hb,hg,hD]
    simp only [low,q,r,L,map_add,map_mul]; ring

/-- Each actual monic centered product20 wire yields a zero remainder at
parameters of the specified B inverse, without requiring nonzero guards. -/
theorem product20_gives_zero_remainder (z : Fin 35 → ℝ) (p : ℝ[X])
    (hp : p = Rank32.wire .product20 (fun i=>C (z i)) X) (hm : p.coeff 32 = 1)
    (hc : p.coeff 31 = 0) :
    ∃ u v w s t b₀ b₁ b₂ b₄ d₈ d₆ d₅ d₄ d₃ d₂ d₁ d₀ : ℝ,
      let c := oct u v w + low b₀ b₁ b₂ b₄
      let d := twelve u v w s t d₈ d₆ d₅ d₄ d₃ d₂ d₁ d₀
      (peel (bBasis c d) (p-c*d^2)).2 = 0 := by
  subst p
  have ⟨a,b⟩ := wire_heads z
  have one := a.symm.trans hm
  rw [one,one_mul,hc] at b
  obtain ⟨u,v,w,s,t,b₀,b₁,b₂,b₄,d₈,d₆,d₅,d₄,d₃,d₂,d₁,d₀,hC,hD⟩ :=
    wire_prefix_coordinates z (by linarith only [b])
  refine ⟨u,v,w,s,t,b₀,b₁,b₂,b₄,d₈,d₆,d₅,d₄,d₃,d₂,d₁,d₀,?_⟩
  dsimp only
  apply (bModel_iff _ _ _ ?_ ?_ ?_ ?_).mpr
  · simpa only [← hC, ← hD] using product20_centered z hm hc
  · unfold oct low; monicity!
  · unfold twelve low; monicity!
  · unfold oct low; compute_degree!
  · unfold twelve low; compute_degree!

private theorem peel_high (fs : List ℝ[X]) (p : ℝ[X]) {j : ℕ}
    (high : ∀ f ∈ fs, f.natDegree < j) : (peel fs p).2.coeff j = p.coeff j := by
  have h := congrArg (fun q : ℝ[X] => q.coeff j) (peel_identity fs p)
  simpa only [coeff_add,linearPart_high fs _ _ high,zero_add] using h.symm

theorem peel_pivots (fs : List ℝ[X]) (p : ℝ[X]) (h : Echelon fs) :
    ∀ f ∈ fs, (peel fs p).2.coeff f.natDegree = 0 := by
  induction fs generalizing p with
  | nil => simp
  | cons f fs ih =>
    obtain ⟨hm,hf,ht⟩ := h
    simp only [List.forall_mem_cons,peel]
    refine ⟨?_,ih _ ht⟩
    simp only [peel_high _ _ hf,coeff_sub,AddMonoidAlgebra.coeff_smul_apply,smul_eq_mul,coeff_natDegree,hm.leadingCoeff,mul_one,sub_self]

theorem normal_top (u v w s t b₀ b₁ b₂ b₄ d₈ d₆ d₅ d₄ d₃ d₂ d₁ d₀ : ℝ) :
    Top (oct u v w + low b₀ b₁ b₂ b₄) 8 0 ∧
    Top (twelve u v w s t d₈ d₆ d₅ d₄ d₃ d₂ d₁ d₀) 12 0 := by
  have Cdeg : (oct u v w + low b₀ b₁ b₂ b₄).natDegree = 8 := by unfold oct low; compute_degree!
  have Ddeg : (twelve u v w s t d₈ d₆ d₅ d₄ d₃ d₂ d₁ d₀).natDegree = 12 := by
    unfold twelve low; compute_degree!
  refine ⟨⟨by unfold oct low; monicity!,Cdeg,?_⟩,⟨by unfold twelve low; monicity!,Ddeg,?_⟩⟩
  · rw [nextCoeff_of_natDegree_pos (by omega),Cdeg]; norm_num [oct,low,coeff_X_pow,coeff_C_mul]
  · rw [nextCoeff_of_natDegree_pos (by omega),Ddeg]; simp only [twelve, low, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X]; norm_num

/-- Only these seventeen coefficients can survive monic pivot reduction.
Ten are the rows used in the seven-parameter recovery. -/
def solvedRows : List ℕ := [30,29,27,26,25,23,18,17,15,11]
def sevenRows : List ℕ := [19,10,9,7,6,5,3]

theorem zero_iff_seventeen (p : ℝ[X]) (hp : p.natDegree ≤ 32) (h32 : p.coeff 32=1)
    (h31 : p.coeff 31=0) (u v w s t b₀ b₁ b₂ b₄ d₈ d₆ d₅ d₄ d₃ d₂ d₁ d₀ : ℝ) :
    let c := oct u v w + low b₀ b₁ b₂ b₄
    let d := twelve u v w s t d₈ d₆ d₅ d₄ d₃ d₂ d₁ d₀
    let r := (peel (bBasis c d) (p-c*d^2)).2
    r = 0 ↔ ∀ i ∈ solvedRows ++ sevenRows, r.coeff i = 0 := by
  let c := oct u v w + low b₀ b₁ b₂ b₄
  let d := twelve u v w s t d₈ d₆ d₅ d₄ d₃ d₂ d₁ d₀
  have ⟨C₁,D₁⟩ := normal_top u v w s t b₀ b₁ b₂ b₄ d₈ d₆ d₅ d₄ d₃ d₂ d₁ d₀
  change Top c 8 0 at C₁
  change Top d 12 0 at D₁
  let r := (peel (bBasis c d) (p-c*d^2)).2
  change r=0 ↔ ∀ i ∈ solvedRows ++ sevenRows, r.coeff i=0
  constructor
  · rintro hr i _; simp [hr]
  · intro checks
    have P : Top (c*d^2) 32 0 := by simpa only [sq,zero_add] using C₁.mul (D₁.mul D₁)
    have hi (j : ℕ) (hj : 30<j) : r.coeff j = 0 := by
      have gt : ∀ f ∈ bBasis c d, f.natDegree<j := by
        norm_num [bBasis,List.forall_mem_cons,natDegree_mul,D₁.monic.ne_zero,C₁.monic.ne_zero,C₁.deg,D₁.deg]; omega
      rw [show r.coeff j = (p-c*d^2).coeff j from peel_high _ _ gt,coeff_sub]
      rcases lt_trichotomy j 32 with lt | eq | above
      · have : j=31 := by omega
        subst j
        have nx := P.next
        rw [nextCoeff_of_natDegree_pos (by have := P.deg; omega),P.deg] at nx
        simpa [h31] using congrArg (fun a : ℝ => 0-a) nx
      · subst j; rw [h32, ← P.deg,coeff_natDegree,P.monic.leadingCoeff,sub_self]
      · rw [coeff_eq_zero_of_natDegree_lt (hp.trans_lt above),
            coeff_eq_zero_of_natDegree_lt (by rw [P.deg]; exact above),sub_self]
    have piv := peel_pivots (bBasis c d) (p-c*d^2) (bBasis_echelon c d C₁.monic D₁.monic C₁.deg D₁.deg)
    change ∀ f ∈ bBasis c d, r.coeff f.natDegree=0 at piv
    norm_num [bBasis,List.forall_mem_cons,natDegree_mul,C₁.monic.ne_zero,D₁.monic.ne_zero,C₁.deg,D₁.deg] at piv
    simp only [solvedRows,sevenRows,List.cons_append,List.nil_append,List.forall_mem_cons] at checks
    ext j
    rw [coeff_zero]
    by_cases hj : 30<j
    · exact hi j hj
    · have le : j ≤ 30 := by omega
      rcases piv with ⟨h28,h24,h22,h21,h20,h16,h14,h13,h12,h8,h4,h2,h1,h0⟩
      rcases checks with ⟨h30,h29,h27,h26,h25,h23,h18,h17,h15,h11,h19,h10,h9,h7,h6,h5,h3,_⟩
      interval_cases j <;> assumption

/-- Base and the five pivots of degree at least 20, collected in the quartic H. -/
def highBlock (c d : ℝ[X]) (a : ℝ) (H : ℝ[X]) : ℝ[X] :=
  c*d^2 + C a*c^2*d + d*c*H

set_option maxHeartbeats 1200000 in
/-- A change by 2k in c1 has only one leading error, at degree 19.
Q is the monic quartic quotient of D by C, E its degree-at-most-six
remainder, M=XQ−T, and T=tX²+qX. H' records the compensating changes
to the degree-22 and degree-21 pivot weights. -/
private theorem shift_low (c d Q E M T H H' : ℝ[X]) (a k : ℝ)
    (hc : c.natDegree ≤ 8) (hd : d.natDegree ≤ 12) (he : E.natDegree ≤ 6)
    (hm : M.natDegree ≤ 5) (ht : T.natDegree ≤ 2) (hh : H'.natDegree ≤ 4)
    (de : d = c*Q+E) (me : M = X*Q-T) (shape : H' = H-2*C k*T-3*C a*C k*X) :
    (highBlock (c+2*C k*X) (d-C k*M) a H' - highBlock c d a H - 2*C k*X*d*E).natDegree ≤ 18 := by
  have rest :
      highBlock (c+2*C k*X) (d-C k*M) a H' - highBlock c d a H - 2*C k*X*d*E =
      C a*C k*c*(X*E+c*T) +
      (C k^2*c*M^2 - 4*C k^2*X*d*M + 2*C k^3*X*M^2) +
      C a*(4*C k^2*X^2*d - 4*C k^2*c*X*M - 4*C k^3*X^2*M) +
      (2*C k*X*d-C k*M*c-2*C k^2*M*X)*H' := by
    rw [de,me,shape]
    simp only [highBlock]; ring
  rw [rest]
  repeat' apply (natDegree_add_le ..).trans (max_le ?_ ?_)
  all_goals (compute_degree; omega)

/-- For a monic degree-twelve register, the
coefficient in degree 19 changes by twice k times the sixth remainder
coefficient. All higher coefficients are invariant under this coordinated
change of source and high readout weights. -/
theorem shift_high_coeff (c d Q E M T H H' : ℝ[X]) (a k : ℝ)
    (hc : c.natDegree ≤ 8) (hd : d.natDegree ≤ 12) (lead : d.coeff 12 = 1)
    (he : E.natDegree ≤ 6) (hm : M.natDegree ≤ 5) (ht : T.natDegree ≤ 2)
    (hh : H'.natDegree ≤ 4) (de : d = c*Q+E) (me : M = X*Q-T)
    (shape : H' = H-2*C k*T-3*C a*C k*X) (j : ℕ) (hj : 19 ≤ j) :
    (highBlock (c+2*C k*X) (d-C k*M) a H').coeff j - (highBlock c d a H).coeff j =
      if j=19 then 2*k*E.coeff 6 else 0 := by
  have low := shift_low c d Q E M T H H' a k hc hd he hm ht hh de me shape
  have eq := coeff_eq_zero_of_natDegree_lt (low.trans_lt (show 18<j by omega))
  simp only [coeff_sub] at eq
  have id : 2*C k*X*d*E = C (2*k)*(X*(d*E)) := by simp only [map_mul,map_ofNat]; ring
  rw [id,coeff_C_mul] at eq
  by_cases e : j=19
  · subst j
    have hdE : (d*E).coeff (12+6) = d.coeff 12 * E.coeff 6 :=
      coeff_mul_add_eq_of_natDegree_le hd he
    rw [show (19:ℕ)=18+1 by decide,coeff_X_mul,hdE,lead,one_mul] at eq
    simp; linarith only [eq]
  · have h : (X*(d*E)).natDegree ≤ 19 := by compute_degree; omega
    rw [coeff_eq_zero_of_natDegree_lt (h.trans_lt (by omega)),mul_zero,sub_zero] at eq
    simpa only [ite_eq_right e] using eq

private def firstFive (c d : ℝ[X]) : List ℝ[X] :=
  [d*(c*c),d*(c*X^4),d*(c*X^2),d*(c*X),d*c]

private def lastNine (c d : ℝ[X]) : List ℝ[X] :=
  [d*X^4,d*X^2,d*X,d,c,X^4,X^2,Polynomial.X,1]

private theorem peel_append (xs ys : List ℝ[X]) (p : ℝ[X]) :
    (peel (xs++ys) p).2 = (peel ys (peel xs p).2).2 := by
  induction xs generalizing p with
  | nil => rfl
  | cons f xs ih => exact ih _

private theorem high_remainder (c d p : ℝ[X]) (_hc : c.Monic) (hd : d.Monic)
    (dc : c.natDegree = 8) (dd : d.natDegree = 12) (j : ℕ) (hj : 19≤j) :
    (peel (bBasis c d) (p-c*d^2)).2.coeff j =
      (peel (firstFive c d) (p-c*d^2)).2.coeff j := by
  rw [show bBasis c d = firstFive c d ++ lastNine c d by rfl,peel_append]
  apply peel_high
  norm_num [lastNine,List.forall_mem_cons,natDegree_mul,_hc.ne_zero,hd.ne_zero,dc,dd]; omega

private theorem high_identity (c d : ℝ[X]) (a b e f g : ℝ) :
    highBlock c d a (low g f e b) =
    c*d^2+linearPart (firstFive c d) [a,b,e,f,g] := by
  simp only [highBlock,low,firstFive,linearPart,smul_eq_C_mul]; ring

private theorem five_weights (c d p : ℝ[X]) :
    ∃ a b e f g : ℝ, (peel (firstFive c d) (p-c*d^2)).2 = p-highBlock c d a (low g f e b) := by
  generalize h : peel (firstFive c d) (p-c*d^2) = z
  have hl : z.1.length = 5 := by rw [← h]; exact peel_length ..
  obtain ⟨cs,r⟩ := z
  change cs.length=5 at hl
  rcases cs with _ | ⟨a,cs⟩ <;> simp at hl
  rcases cs with _ | ⟨b,cs⟩ <;> simp at hl
  rcases cs with _ | ⟨e,cs⟩ <;> simp at hl
  rcases cs with _ | ⟨f,cs⟩ <;> simp at hl
  rcases cs with _ | ⟨g,cs⟩ <;> simp at hl
  subst cs
  refine ⟨a,b,e,f,g,?_⟩
  have eq := peel_identity (firstFive c d) (p-c*d^2)
  rw [h] at eq
  rw [high_identity]
  dsimp only at eq ⊢
  linear_combination -eq

private theorem peel_fixed (fs : List ℝ[X]) (wc : List ℝ) (r : ℝ[X]) (hf : Echelon fs)
    (len : wc.length = fs.length) (hr : ∀ f ∈ fs, r.coeff f.natDegree = 0) :
    (peel fs (linearPart fs wc + r)).2 = r := by
  induction fs generalizing wc with
  | nil => obtain rfl : wc=[] := List.length_eq_zero_iff.mp len; simp [linearPart,peel]
  | cons f fs ih =>
    obtain ⟨hm,high,tail⟩ := hf
    cases wc with
    | nil => simp at len
    | cons a w =>
      have top : (a • f + linearPart fs w + r).coeff f.natDegree = a := by
        simp [linearPart_high fs w _ high,coeff_natDegree,hm.leadingCoeff,smul_eq_mul,hr f (by simp)]
      simp only [linearPart,peel,top]
      rw [show a • f + linearPart fs w + r - a • f = linearPart fs w+r by abel]
      exact ih w tail (by simpa using len) (fun g hg => hr g (by simp [hg]))

private theorem first_echelon (c d : ℝ[X]) (hc : c.Monic) (hd : d.Monic)
    (dc : c.natDegree=8) (dd : d.natDegree=12) : Echelon (firstFive c d) := by
  norm_num [firstFive,Echelon,List.forall_mem_cons,Monic.mul,Monic.pow,monic_X,hc,hd,
    natDegree_mul,hc.ne_zero,hd.ne_zero,dc,dd]

private theorem five_remainder (c d p : ℝ[X]) (a b e f g : ℝ) (hc : c.Monic) (hd : d.Monic)
    (dc : c.natDegree=8) (dd : d.natDegree=12)
    (fit : ∀ v ∈ firstFive c d, (p-highBlock c d a (low g f e b)).coeff v.natDegree=0) :
    (peel (firstFive c d) (p-c*d^2)).2 = p-highBlock c d a (low g f e b) := by
  have eq : p-c*d^2 = linearPart (firstFive c d) [a,b,e,f,g]+(p-highBlock c d a (low g f e b)) := by
    rw [high_identity]; abel
  conv_lhs => rw [eq]
  exact peel_fixed _ _ _ (first_echelon c d hc hd dc dd) rfl fit

/-- The literal pivot-remainder coefficients above degree eighteen under a
change of c1, with D refitted in degrees five and three. -/
theorem shift_remainder (p c d Q E M : ℝ[X]) (q t k : ℝ)
    (hc : c.Monic) (hd : d.Monic) (dc : c.natDegree=8) (dd : d.natDegree=12)
    (he : E.natDegree ≤ 6) (hm : M.natDegree ≤ 5)
    (de : d=c*Q+E) (me : M=X*Q-(C t*X^2+C q*X)) (j : ℕ) (hj : 19 ≤ j) :
    let c' := c+2*C k*X
    let d' := d-C k*M
    (peel (bBasis c' d') (p-c'*d'^2)).2.coeff j =
      (peel (bBasis c d) (p-c*d^2)).2.coeff j - if j=19 then 2*k*E.coeff 6 else 0 := by
  let c' := c+2*C k*X
  let d' := d-C k*M
  change (peel (bBasis c' d') (p-c'*d'^2)).2.coeff j = _
  have cl : (2*C k*X).natDegree < c.natDegree := by rw [dc]; compute_degree!
  have dl : (-(C k*M)).natDegree < d.natDegree := by rw [dd,natDegree_neg]; compute_degree; omega
  have hc' : c'.Monic := hc.add_of_left (degree_lt_degree cl)
  have hd' : d'.Monic := by simpa [d',sub_eq_add_neg] using hd.add_of_left (degree_lt_degree dl)
  have dc' : c'.natDegree=8 := (natDegree_add_eq_left_of_natDegree_lt cl).trans dc
  have dd' : d'.natDegree=12 := by simpa [d',sub_eq_add_neg] using (natDegree_add_eq_left_of_natDegree_lt dl).trans dd
  obtain ⟨a,b,e,f,g,base⟩ := five_weights c d p
  let H := low g f e b
  let H' := low g (f-2*k*q-3*a*k) (e-2*k*t) b
  let T := C t*X^2+C q*X
  have corr : H'=H-2*C k*T-3*C a*C k*X := by
    simp only [H',H,T,low,map_sub,map_mul,map_ofNat]; ring
  have lead : d.coeff 12=1 := by rw [← dd,coeff_natDegree,hd.leadingCoeff]
  have diff (i : ℕ) (hi : 19 ≤ i) :
      (highBlock c' d' a H').coeff i - (highBlock c d a H).coeff i =
        if i=19 then 2*k*E.coeff 6 else 0 :=
    shift_high_coeff c d Q E M T H H' a k dc.le dd.le lead he hm
      (by dsimp only [T]; compute_degree!) (by dsimp only [H',low]; compute_degree!) de me corr i hi
  have old := peel_pivots (firstFive c d) (p-c*d^2) (first_echelon c d hc hd dc dd)
  rw [base] at old
  norm_num [firstFive,List.forall_mem_cons,natDegree_mul,hc.ne_zero,hd.ne_zero,dc,dd,coeff_sub,sub_eq_zero] at old
  have fit : ∀ v ∈ firstFive c' d', (p-highBlock c' d' a H').coeff v.natDegree=0 := by
    norm_num [firstFive,List.forall_mem_cons,natDegree_mul,hc'.ne_zero,hd'.ne_zero,dc',dd',coeff_sub,sub_eq_zero]
    rcases old with ⟨h28,h24,h22,h21,h20⟩
    have same (i : ℕ) (hi : 20 ≤ i) :
        (highBlock c d a H).coeff i = (highBlock c' d' a H').coeff i := by
      have h := diff i (by omega)
      rw [ite_eq_right (by omega : i ≠ 19),sub_eq_zero] at h
      exact h.symm
    exact ⟨h28.trans (same 28 (by decide)),h24.trans (same 24 (by decide)),
      h22.trans (same 22 (by decide)),h21.trans (same 21 (by decide)),h20.trans (same 20 (by decide))⟩
  have changed := five_remainder c' d' p a b (e-2*k*t) (f-2*k*q-3*a*k) g hc' hd' dc' dd' fit
  rw [high_remainder c' d' p hc' hd' dc' dd' j hj,changed,high_remainder c d p hc hd dc dd j hj,base]
  simp only [coeff_sub]
  change p.coeff j-(highBlock c' d' a H').coeff j = p.coeff j-(highBlock c d a H).coeff j-_
  linarith only [diff j hj]

def tSix (u v s t b₂ b₄ d₈ d₆ : ℝ) : ℝ :=
  d₆-b₂-b₄*s-v*t-u*(d₈-b₄-u*s)

/-- The degree-19 elimination for the actual coefficient parametrization.
At the indicated shift z the six higher solved rows also retain their
values, since the displayed identity holds at every j ≥ 19. -/
theorem c1_shift (p : ℝ[X]) (u v w s t b₀ b₁ b₂ b₄ d₈ d₆ d₅ d₄ d₃ d₂ d₁ d₀ z : ℝ)
    (j : ℕ) (hj : 19 ≤ j) :
    let c := oct u v w + low b₀ b₁ b₂ b₄
    let d := twelve u v w s t d₈ d₆ d₅ d₄ d₃ d₂ d₁ d₀
    let c' := oct u v w + low b₀ (b₁+z) b₂ b₄
    let d' := twelve u v w s t d₈ d₆ (d₅-z/2) d₄ (d₃-s*z/2) d₂ d₁ d₀
    (peel (bBasis c' d') (p-c'*d'^2)).2.coeff j =
      (peel (bBasis c d) (p-c*d^2)).2.coeff j - if j=19 then z*tSix u v s t b₂ b₄ d₈ d₆ else 0 := by
  let c := oct u v w + low b₀ b₁ b₂ b₄
  let d := twelve u v w s t d₈ d₆ d₅ d₄ d₃ d₂ d₁ d₀
  let q := d₈-b₄-u*s
  let Q : ℝ[X] := X^4+C s*X^2+C t*X+C q
  let M : ℝ[X] := X^5+C s*X^3
  let E : ℝ[X] := C (tSix u v s t b₂ b₄ d₈ d₆)*X^6 +
    C (d₅-b₁-w*s-b₄*t-v*q)*X^5+C (d₄-b₀-b₂*s-w*t-b₄*q)*X^4+
    C (d₃-b₁*s-b₂*t-w*q)*X^3+C (d₂-b₀*s-b₁*t-b₂*q)*X^2+
    C (d₁-b₀*t-b₁*q)*X+C (d₀-b₀*q)
  have de : d=c*Q+E := by
    simp only [d,c,oct,low,twelve,E,Q,q,tSix,map_sub,map_add,map_mul]; ring
  have me : M=X*Q-(C t*X^2+C q*X) := by dsimp only [M,Q]; ring
  have ⟨ch,dh⟩ := normal_top u v w s t b₀ b₁ b₂ b₄ d₈ d₆ d₅ d₄ d₃ d₂ d₁ d₀
  have shift := shift_remainder p c d Q E M q t (z/2) ch.monic dh.monic ch.deg dh.deg
    (by dsimp only [E]; compute_degree!) (by dsimp only [M]; compute_degree!) de me j hj
  have eu : E.coeff 6=tSix u v s t b₂ b₄ d₈ d₆ := by
    dsimp only [E]; simp only [coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C]; norm_num
  have h2 : 2*C (z/2) = (C z : ℝ[X]) := by rw [← map_ofNat (f:=C) 2,← map_mul]; congr 1; ring
  have ec : c+2*C (z/2)*X = oct u v w+low b₀ (b₁+z) b₂ b₄ := by
    rw [h2]; simp only [c,low,map_add]; ring
  have ed : d-C (z/2)*M = twelve u v w s t d₈ d₆ (d₅-z/2) d₄ (d₃-s*z/2) d₂ d₁ d₀ := by
    have ez : s*z/2=s*(z/2) := by ring
    simp only [d,M,twelve,ez,map_sub,map_mul]; ring
  dsimp only at shift ⊢
  rw [ec,ed,eu,show 2*(z/2)=z by ring] at shift
  exact shift

/-- Evaluation on the explicit centered B coordinates. -/
def residual (p : ℝ[X]) (u v w s t b₀ b₁ b₂ b₄ d₈ d₆ d₅ d₄ d₃ d₂ d₁ d₀ : ℝ) : ℝ[X] :=
  let c := oct u v w + low b₀ b₁ b₂ b₄
  let d := twelve u v w s t d₈ d₆ d₅ d₄ d₃ d₂ d₁ d₀
  (peel (bBasis c d) (p-c*d^2)).2

/-- Exactly one value of c1 cancels row 19 when the slope is nonzero. -/
theorem c1_zero_iff (p : ℝ[X]) (u v w s t b₀ b₂ b₄ d₈ d₆ d₅ d₄ d₃ d₂ d₁ d₀ z : ℝ)
    (ht : tSix u v s t b₂ b₄ d₈ d₆ ≠ 0) :
    (residual p u v w s t b₀ z b₂ b₄ d₈ d₆ (d₅-z/2) d₄ (d₃-s*z/2) d₂ d₁ d₀).coeff 19 = 0 ↔
    z = (residual p u v w s t b₀ 0 b₂ b₄ d₈ d₆ d₅ d₄ d₃ d₂ d₁ d₀).coeff 19 /
        tSix u v s t b₂ b₄ d₈ d₆ := by
  have step := c1_shift p u v w s t b₀ 0 b₂ b₄ d₈ d₆ d₅ d₄ d₃ d₂ d₁ d₀ z 19 le_rfl
  simp only [zero_add,ite_true] at step
  unfold residual
  rw [step,sub_eq_zero,eq_div_iff ht]
  exact eq_comm

/-- The prefix guard read directly from an actual pair of normalized registers. -/
def guardAt (c d : ℝ[X]) : ℝ :=
  c.coeff 3+2*d.coeff 10*d.coeff 9-3*c.coeff 6*d.coeff 9-
    3*c.coeff 5*d.coeff 10+4*c.coeff 6*c.coeff 5

end
end MultiplicationBudget.Degree32BLinear
