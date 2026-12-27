import SecondPoleLinkPeakDirectionCResolve

/- After division by v, eliminate the two auxiliary coordinates for s and r.
The factor 9 is the inverse of 5184 in characteristic 31. -/
namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
open MultiplicationBudget.BReflection MF25.ReflectionSixthPacket.RatJet
open MultiplicationBudget.BReflection.Balanced (Term Codes evalTerms termEval decode key_prod)
noncomputable section
set_option maxHeartbeats 30000000
set_option maxRecDepth 65000

open IsLocalRing
open MultiplicationBudget.BReflection.Balanced (ground ground_lift ground_small)


section
variable {R : Type} [CommRing R]

def cLast (l : R) (z : Fin 11→R) (β η : R) (i : Fin 3) :=
  constantPart 1 l z (hi i)+β*readC l z (blockX i)+η*readC l z (blockM i)-
    9*constantPart 1 l z 5*readC l z (blockS i)-9*trim6 l z*readC l z (blockR i)

structure CFinal (l : R) (z : Fin 11→R) (β η : R) : Prop where
  x : z 1=0
  s : z 5=0
  d : z 10=0
  u : z 4=2*z 3
  initial : ∀ i,coefficient 1 l z (hi i)=0
  origin : constantPart 1 l z 0=0
  four : constantPart 1 l z 4-103680*β*z 8=0
  seven : trim7 l z+β*J l z=0
  last : ∀ i,cLast l z β η i=0

theorem trim6_map {F : Type} [CommRing F] (φ : R→+*F) (l : R) (z : Fin 11→R) :
    φ (trim6 l z)=trim6 (φ l) (φ ∘ z) := by
  simp only [trim6,constant_map,map_add,map_mul,map_one,map_ofNat]

theorem trim7_map {F : Type} [CommRing F] (φ : R→+*F) (l : R) (z : Fin 11→R) :
    φ (trim7 l z)=trim7 (φ l) (φ ∘ z) := by
  simp only [trim7,constant_map,map_add,map_mul,map_one,map_ofNat,Function.comp_apply]

theorem compensate_residue {F : Type} [Field F] [CharP F 31] (l : F) (z : Fin 11→F)
    (i : Fin 3) (β η s d : F) (h5 : constantPart 1 l z 5+5184*s=0)
    (h6 : trim6 l z+5184*d=0)
    (e : constantPart 1 l z (hi i)+β*readC l z (blockX i)+s*readC l z (blockS i)+
      d*readC l z (blockR i)+η*readC l z (blockM i)=0) :
    cLast l z β η i=0 := by
  have h31 : (31:F)=0 := by simpa using CharP.cast_eq_zero F 31
  unfold cLast
  linear_combination e-readC l z (blockS i)*(9*h5-1505*s*h31)-
    readC l z (blockR i)*(9*h6-1505*d*h31)

theorem CCleared.limitC [IsDomain R] [IsLocalRing R] [CharP (ResidueField R) 31]
    {l v : R} {z : Fin 11→R} (p : CCleared l v z)
    (prior : CPrior (residue R l) (residue R ∘ z)) (small : residue R v=0) :
    ∃ β η,CFinal (residue R l) (residue R ∘ z) β η := by
  let r := residue R
  obtain ⟨⟨β,x⟩,⟨s,hs⟩,⟨d,hd⟩,⟨η,u⟩⟩ := p.resolve prior small
  have h4 : constantPart 1 l z 4-103680*β*z 8=0 := by
    apply mul_left_cancel₀ p.nz
    have q := p.part4
    rw [x] at q
    linear_combination q
  have h5 : constantPart 1 l z 5+5184*s=0 := by
    apply mul_left_cancel₀ p.nz
    have q := p.part5
    rw [hs] at q
    linear_combination q
  have h6 : trim6 l z+5184*d=0 := by
    apply mul_left_cancel₀ p.nz
    have q := p.part6
    rw [hd] at q
    linear_combination q
  have h7 : trim7 l z+β*J l z=0 := by
    apply mul_left_cancel₀ p.nz
    have q := p.part7
    rw [x] at q
    linear_combination q
  refine ⟨r β,r η,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [Function.comp_apply,x,map_mul,small,zero_mul]
  · rw [Function.comp_apply,hs,map_mul,small,zero_mul]
  · rw [Function.comp_apply,hd,map_mul,small,zero_mul]
  · have b := congrArg (residue R) u
    rw [map_sub,map_mul,map_ofNat,map_mul,small,zero_mul] at b
    exact sub_eq_zero.mp b
  · intro i
    have b := congrArg (residue R) (p.row (hi i))
    rw [map_add,map_mul,small,zero_mul,zero_add,coefficient_map,map_one,map_zero] at b
    exact b
  · have b := congrArg r (p.start 0 (by decide))
    rw [constant_map,map_one,map_zero] at b
    exact b
  · have b := congrArg r h4
    rw [map_sub,constant_map,map_one,map_mul,map_mul,map_ofNat,map_zero] at b
    exact b
  · have b := congrArg r h7
    rw [map_add,trim7_map,map_mul,J_map,map_zero] at b
    exact b
  intro i
  have a : constantPart 1 l z (hi i)+β*readC l z (blockX i)+s*readC l z (blockS i)+
      d*readC l z (blockR i)+η*readC l z (blockM i)=0 := by
    apply mul_left_cancel₀ p.nz
    have q := p.part i
    rw [x,hs,hd,u] at q
    linear_combination q
  have e := congrArg r a
  have m := congrArg r h5
  have n := congrArg r h6
  simp only [map_add,map_mul,map_ofNat,readC_map,trim6_map,constant_map,map_one,map_zero] at e m n
  exact compensate_residue _ _ _ _ _ _ _ m n e

#print axioms cLast
#print axioms trim6_map
#print axioms trim7_map
#print axioms compensate_residue
#print axioms CCleared.limitC
end

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31


/- Translate an arbitrary integer power list to the remaining c-pole
coordinates. Positions one and four become the compensated coordinates,
and position six holds the residue of the dilation. -/
namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
open MultiplicationBudget.BReflection MF25.ReflectionSixthPacket.RatJet
open MultiplicationBudget.BReflection.Balanced (Term Codes evalTerms termEval decode key_prod)
noncomputable section
set_option maxHeartbeats 30000000
set_option maxRecDepth 65000

open IsLocalRing
open MultiplicationBudget.BReflection.Balanced (ground ground_lift ground_small)


namespace CodesC
def retain (m : PowerTerm) := decide (m.x=0 ∧ m.s=0 ∧ m.c=0 ∧ m.r=0)

def project (m : PowerTerm) : Term :=
  ⟨m.coeff*2^m.u,![m.d,0,m.f,m.t+m.u,0,0,m.l,m.w,m.b,m.g,0]⟩

def restrict (p : List PowerTerm) : List Term := (p.filter retain).map project

def productTerm (a b : Term) : Term := ⟨a.c*b.c,fun i=>a.e i+b.e i⟩
def product (p q : List Term) := p.flatMap fun t=>q.map (productTerm t)
def C (n : ℤ) : List Term := [⟨n,fun _=>0⟩]
def X (i : Fin 11) : List Term := [⟨1,fun j=>if i=j then 1 else 0⟩]

variable {K : Type} [CommRing K]
def coords (l : K) (z : Fin 11→K) (β η : K) : Fin 11→K :=
  ![z 0,β,z 2,z 3,η,0,l,z 7,z 8,z 9,0]

theorem productTerm_eval (y : Fin 11→K) (a b : Term) :
    termEval y (productTerm a b)=termEval y a*termEval y b := by
  simp only [termEval,productTerm,pow_add,Finset.prod_mul_distrib,Int.cast_mul]
  ring

theorem product_eval (y : Fin 11→K) (p q : List Term) :
    evalTerms (product p q) y=evalTerms p y*evalTerms q y := by
  induction p with
  | nil => simp [product,evalTerms]
  | cons a p ih =>
    unfold evalTerms product at ih ⊢
    rw [List.flatMap_cons,List.map_append,List.sum_append,List.map_map,ih,
      List.map_cons,List.sum_cons,add_mul]
    simp only [Function.comp_def,productTerm_eval,List.sum_map_mul_left]

theorem append_eval (y : Fin 11→K) (p q : List Term) :
    evalTerms (p++q) y=evalTerms p y+evalTerms q y := by simp [evalTerms]

theorem C_eval (y : Fin 11→K) (n : ℤ) : evalTerms (C n) y=n := by
  simp [evalTerms,C,termEval]

theorem X_eval (y : Fin 11→K) (i : Fin 11) : evalTerms (X i) y=y i := by
  have f (j : Fin 11) : y j^(if i=j then 1 else 0 : ℕ)=if i=j then y j else 1 := by
    split <;> simp
  simp [X,evalTerms,termEval,f]

variable {l β η : K} {z : Fin 11→K}

theorem project_eval (h : CFinal l z β η) (c : z 6=0) (m : PowerTerm) :
    upto (packed 1 l z) m=
      if retain m then termEval (coords l z β η) (project m) else 0 := by
  rw [Balanced.termEval_explicit]
  change 1^m.a*l^m.l*((m.coeff:K)*z 0^m.d*z 1^m.x*z 2^m.f*z 3^m.t*z 4^m.u*
    z 5^m.s*z 6^m.c*z 7^m.w*z 8^m.b*z 9^m.g*z 10^m.r)=
      if retain m then ((m.coeff*2^m.u:ℤ):K)*z 0^m.d*β^0*z 2^m.f*z 3^(m.t+m.u)*
        η^0*0^0*l^m.l*z 7^m.w*z 8^m.b*z 9^m.g*0^0 else 0
  rw [h.x,h.s,h.d,c,h.u]
  by_cases e : m.x=0
  · by_cases s : m.s=0
    · by_cases d : m.c=0
      · by_cases r : m.r=0
        · simp [retain,e,s,d,r,pow_add,mul_pow]
          ring
        simp [retain,r,zero_pow r]
      simp [retain,d,zero_pow d]
    simp [retain,s,zero_pow s]
  simp [retain,e,zero_pow e]

theorem restrict_eval (h : CFinal l z β η) (c : z 6=0) (p : List PowerTerm) :
    evalTerms (restrict p) (coords l z β η)=readC l z p := by
  unfold evalTerms restrict readC readPoly
  induction p with
  | nil => rfl
  | cons m p ih =>
    rw [List.map_cons,List.sum_cons,project_eval h c]
    cases e : retain m <;> simp [e,ih,-List.map_map]

#print axioms retain
#print axioms project
#print axioms restrict
#print axioms productTerm
#print axioms product
#print axioms C
#print axioms X
#print axioms coords
#print axioms productTerm_eval
#print axioms product_eval
#print axioms append_eval
#print axioms C_eval
#print axioms X_eval
#print axioms project_eval
#print axioms restrict_eval
end CodesC

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31


/- The nine compensated rows in the exact order of systems 194–197. -/
namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
open MultiplicationBudget.BReflection MF25.ReflectionSixthPacket.RatJet
open MultiplicationBudget.BReflection.Balanced (Term Codes evalTerms termEval decode key_prod)
noncomputable section
set_option maxHeartbeats 30000000
set_option maxRecDepth 65000

open IsLocalRing
open MultiplicationBudget.BReflection.Balanced (ground ground_lift ground_small)


namespace CodesC

def fixed (i : Fin 11) := restrict (fixedC (powers i))
def slope (i : Fin 11) := restrict (slopeC (powers i))
def factor6 := fixed 6++product (product (C 2) (X 6)) (fixed 4)
def factor7 := fixed 7++product (C 2) (fixed 6)++product (product (C 2) (X 8)) (fixed 5)++
  product (X 6++product (C 2) (X 0)) (fixed 4)
def factorJ := product (C 6480) (X 7)++product (product (C (-311040)) (X 0)) (X 8)++
  product (product (C 259200) (X 6)) (X 8)
def four := fixed 4++product (product (C (-103680)) (X 1)) (X 8)
def seven := factor7++product (X 1) factorJ
def endRow (i : Fin 3) :=
  fixed (hi i)++product (X 1) (restrict (blockX i))++product (X 4) (restrict (blockM i))++
    product (product (C (-9)) (fixed 5)) (restrict (blockS i))++
    product (product (C (-9)) factor6) (restrict (blockR i))

def matrix : Fin 9→List Term :=
  ![slope 8,slope 9,slope 10,fixed 0,four,seven,endRow 0,endRow 1,endRow 2]

variable {K : Type} [CommRing K] {l β η : K} {z : Fin 11→K}
    (p : CFinal l z β η) (c : z 6=0)
include p c
theorem fixed_eval (i : Fin 11) :
    evalTerms (fixed i) (coords l z β η)=constantPart 1 l z i :=
  restrict_eval p c _

theorem slope_eval (i : Fin 11) :
    evalTerms (slope i) (coords l z β η)=coefficient 1 l z i :=
  restrict_eval p c _

theorem factor6_eval : evalTerms factor6 (coords l z β η)=trim6 l z := by
  simp only [factor6,append_eval,product_eval,C_eval,X_eval,fixed_eval p c,Int.cast_ofNat]
  rfl

theorem factor7_eval : evalTerms factor7 (coords l z β η)=trim7 l z := by
  simp only [factor7,append_eval,product_eval,C_eval,X_eval,fixed_eval p c,Int.cast_ofNat]
  rfl

omit c in
theorem factorJ_eval : evalTerms factorJ (coords l z β η)=J l z := by
  norm_num [factorJ,append_eval,product_eval,C_eval,X_eval,coords,J,p.x]
  ring

theorem four_zero : evalTerms four (coords l z β η)=0 := by
  simp only [four,append_eval,product_eval,C_eval,X_eval,fixed_eval p c,Int.cast_neg,Int.cast_ofNat]
  change constantPart 1 l z 4+ -103680*β*z 8=0
  linear_combination p.four

theorem seven_zero : evalTerms seven (coords l z β η)=0 := by
  rw [seven,append_eval,product_eval,X_eval,factor7_eval p c,factorJ_eval p]
  exact p.seven

theorem end_zero (i : Fin 3) : evalTerms (endRow i) (coords l z β η)=0 := by
  simp only [endRow,append_eval,product_eval,C_eval,X_eval,fixed_eval p c,factor6_eval p c,
    restrict_eval p c,Int.cast_neg,Int.cast_ofNat]
  change constantPart 1 l z (hi i)+β*readC l z (blockX i)+η*readC l z (blockM i)+
    -9*constantPart 1 l z 5*readC l z (blockS i)+ -9*trim6 l z*readC l z (blockR i)=0
  have q := p.last i
  unfold cLast at q
  linear_combination q

theorem matrix_zero (j : Fin 9) : evalTerms (matrix j) (coords l z β η)=0 := by
  fin_cases j
  · exact (slope_eval p c 8).trans (p.initial 0)
  · exact (slope_eval p c 9).trans (p.initial 1)
  · exact (slope_eval p c 10).trans (p.initial 2)
  · exact (fixed_eval p c 0).trans p.origin
  · exact four_zero p c
  · exact seven_zero p c
  · exact end_zero p c 0
  · exact end_zero p c 1
  exact end_zero p c 2

#print axioms fixed
#print axioms slope
#print axioms factor6
#print axioms factor7
#print axioms factorJ
#print axioms four
#print axioms seven
#print axioms endRow
#print axioms matrix
#print axioms fixed_eval
#print axioms slope_eval
#print axioms factor6_eval
#print axioms factor7_eval
#print axioms factorJ_eval
#print axioms four_zero
#print axioms seven_zero
#print axioms end_zero
#print axioms matrix_zero
end CodesC
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
