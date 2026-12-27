import SecondPoleLinkPeakDirectionDeterminant
import FirstPoleTiedSubring

/- The nonzero coordinate of a weighted leading form must have positive
weight. Integral parameters of weight zero are kept without rescaling. -/
namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
open MultiplicationBudget.BReflection MF25.ReflectionSixthPacket.RatJet
open MultiplicationBudget.BReflection.Balanced (Term Codes evalTerms termEval decode key_prod)
noncomputable section
set_option maxHeartbeats 30000000
set_option maxRecDepth 65000

open IsLocalRing
open MultiplicationBudget.BReflection.Balanced (ground ground_lift ground_small ground_ne)

variable {n : ℕ} {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {V : Valuation K Γ} {w : Fin n→ℕ} {x : Fin n→K}

structure Scaling (V : Valuation K Γ) (w : Fin n→ℕ) (x : Fin n→K) where
  q : K
  nz : q≠0
  small : V q<1
  y : Fin n→V.valuationSubring
  eq : ∀ i,x i=q^(w i)*(y i:K)
  unit : ∃ i,0<w i ∧ y i=1

def Scaling.head (p : Scaling V w x) := residue V.valuationSubring ∘ p.y

theorem Scaling.zero_weight (p : Scaling V w x) (i : Fin n) (e : w i=0) :
    p.head i=ground V (x i) := by
  rw [p.eq i,e,pow_zero,one_mul,ground_lift V (p.y i)]
  rfl

theorem Scaling.nonzero (p : Scaling V w x) : ∃ i,0<w i ∧ p.head i≠0 := by
  obtain ⟨k,hk,t⟩ := p.unit
  refine ⟨k,hk,?_⟩
  rw [Scaling.head,Function.comp_apply,t,map_one]
  exact one_ne_zero

theorem Scaling.null (p : Scaling V w x) (h : ∀ i,0<w i → p.head i=0) : False := by
  obtain ⟨i,hi,nz⟩ := p.nonzero
  exact nz (h i hi)

theorem scale_positive [IsAlgClosed K] (V : Valuation K Γ) (w : Fin n→ℕ) (x : Fin n→K)
    (bound : ∀ i,V (x i)≤1) (small : ∀ i,0<w i → V (x i)<1)
    (nz : ∃ i,0<w i ∧ x i≠0) : Nonempty (Scaling V w x) := by
  classical
  let I := {i : Fin n // 0<w i}
  let y : I→K := fun i=>x i.val
  let a : I→ℕ := fun i=>w i.val
  have pa : ∀ i,0<a i := fun i=>i.property
  obtain ⟨i,hi,xi⟩ := nz
  obtain ⟨k,hk,allk⟩ := positive_weight_max a pa (fun i=>V (y i))
    ⟨⟨i,hi⟩,(map_ne_zero V).mpr xi⟩
  have ne : y k≠0 := (map_ne_zero V).mp hk
  obtain ⟨q,hq⟩ := IsAlgClosed.exists_pow_nat_eq (y k) (pa k)
  obtain ⟨z,eqz,zk⟩ := weighted_normalize_from_root V a pa y k q hq ne allk
  have nonzero : q≠0 := by
    intro h
    rw [h,zero_pow (pa k).ne'] at hq
    exact ne hq.symm
  have sq : V q<1 := by
    by_contra! h
    have t : 1≤V (y k) := by rw [←hq,map_pow];exact one_le_pow₀ h
    exact (small _ k.property).not_ge t
  let f (j : Fin n) : V.valuationSubring :=
    if e : 0<w j then z ⟨j,e⟩ else ⟨x j,bound j⟩
  refine ⟨⟨q,nonzero,sq,f,?_,k.val,k.property,?_⟩⟩
  · intro j
    by_cases e : 0<w j
    · rw [show f j=z ⟨j,e⟩ by simp [f,e]]
      exact eqz ⟨j,e⟩
    have ew : w j=0 := Nat.eq_zero_of_not_pos e
    rw [ew,pow_zero,one_mul,show f j=⟨x j,bound j⟩ by simp [f,e]]
  rw [show f k.val=z k by simp [f,k.property],zk]

#print axioms Scaling.head
#print axioms Scaling.zero_weight
#print axioms Scaling.nonzero
#print axioms Scaling.null
#print axioms scale_positive

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31


/- A weighted slice is a filter of the actual integer terms. Before
reducing the coefficients, the entire polynomial is divided by the
same power of the scale, with a checked nonnegative residual exponent. -/
namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
open MultiplicationBudget.BReflection MF25.ReflectionSixthPacket.RatJet
open MultiplicationBudget.BReflection.Balanced (Term Codes evalTerms termEval decode key_prod)
noncomputable section
set_option maxHeartbeats 30000000
set_option maxRecDepth 65000

open IsLocalRing
open MultiplicationBudget.BReflection.Balanced (ground ground_lift ground_small)


def mass (w : Fin 13→ℕ) (m : PowerTerm) :=
  w 0*m.a+w 1*m.l+w 2*m.d+w 3*m.x+w 4*m.f+w 5*m.t+w 6*m.u+w 7*m.s+
    w 8*m.c+w 9*m.w+w 10*m.b+w 11*m.g+w 12*m.r

def powers (j : Fin 11) := (polys j).map (powerTerm j)

def slice (p : List PowerTerm) (w : Fin 13→ℕ) (d : ℕ) :=
  p.filter fun m=>decide (mass w m=d)

def certified (p : List PowerTerm) (w : Fin 13→ℕ) (d : ℕ) :=
  p.all fun m=>decide (d≤mass w m)

section
variable {K F : Type} [CommRing K] [CommRing F]

def packed (A L : K) (z : Fin 11→K) : Fin 13→K :=
  ![A,L,z 0,z 1,z 2,z 3,z 4,z 5,z 6,z 7,z 8,z 9,z 10]

def upto (x : Fin 13→K) (m : PowerTerm) : K :=
  x 0^m.a * x 1^m.l * ((m.coeff:K)*x 2^m.d*x 3^m.x*x 4^m.f*x 5^m.t*x 6^m.u*x 7^m.s*
    x 8^m.c*x 9^m.w*x 10^m.b*x 11^m.g*x 12^m.r)

def readPoly (x : Fin 13→K) (p : List PowerTerm) := (p.map (upto x)).sum

theorem packed_eq (A L : K) (z : Fin 11→K) (j : Fin 11) :
    readPoly (packed A L z) (powers j)=liftRow A L z j := by
  rw [powerTerms]
  rfl

theorem upto_map (φ : K→+*F) (x : Fin 13→K) (m : PowerTerm) :
    φ (upto x m)=upto (φ ∘ x) m := by
  simp only [upto,map_mul,map_pow,map_intCast,Function.comp_apply]

theorem upto_scale (q : K) (w : Fin 13→ℕ) (x y : Fin 13→K)
    (e : ∀ i,x i=q^(w i)*y i) (m : PowerTerm) :
    upto x m=q^(mass w m)*upto y m := by
  simp only [upto,e,mul_pow,←pow_mul,mass,pow_add]
  ring

def reduced (q : K) (y : Fin 13→K) (p : List PowerTerm) (w : Fin 13→ℕ) (d : ℕ) :=
  (p.map fun m=>q^(mass w m-d)*upto y m).sum

theorem reduced_map (φ : K→+*F) (q : K) (y : Fin 13→K) (p : List PowerTerm)
    (w : Fin 13→ℕ) (d : ℕ) :
    φ (reduced q y p w d)=reduced (φ q) (φ ∘ y) p w d := by
  simp only [reduced,map_list_sum,List.map_map,Function.comp_def,map_mul,map_pow,upto_map]

theorem reduced_scale (q : K) (x y : Fin 13→K) (p : List PowerTerm)
    (w : Fin 13→ℕ) (d : ℕ) (e : ∀ i,x i=q^(w i)*y i)
    (h : certified p w d=true) : readPoly x p=q^d*reduced q y p w d := by
  unfold readPoly reduced
  rw [←List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro m hm
  have le : d≤mass w m := of_decide_eq_true (List.all_eq_true.mp h m hm)
  rw [upto_scale q w x y e,←mul_assoc,←pow_add,Nat.add_sub_of_le le]

theorem reduced_zero (y : Fin 13→K) (p : List PowerTerm)
    (w : Fin 13→ℕ) (d : ℕ) (h : certified p w d=true) :
    reduced 0 y p w d=readPoly y (slice p w d) := by
  induction p with
  | nil => rfl
  | cons m p ih =>
    rw [certified,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    have hm : d≤mass w m := h.1
    specialize ih h.2
    unfold reduced readPoly slice at ih ⊢
    rw [List.map_cons,List.sum_cons,ih]
    by_cases e : mass w m=d
    · simp [e]
    have ne : mass w m-d≠0 := by omega
    simp [zero_pow ne,e]

end

theorem Scaling.read {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {V : Valuation K Γ} {x : Fin 13→K} {w : Fin 13→ℕ} (s : Scaling V w x)
    (p : List PowerTerm) (d : ℕ) (h : certified p w d=true) (z : readPoly x p=0) :
    readPoly s.head (slice p w d)=0 := by
  let A := V.valuationSubring
  let t : A := ⟨s.q,s.small.le⟩
  have r : reduced t s.y p w d=0 := by
    apply A.subtype_injective
    rw [reduced_map,map_zero]
    have e := reduced_scale s.q x (A.subtype ∘ s.y) p w d s.eq h
    exact (mul_eq_zero.mp (e.symm.trans z)).resolve_left (pow_ne_zero _ s.nz)
  have c : residue A t=0 := (ground_lift V t).symm.trans (ground_small V s.small)
  have k := congrArg (residue A) r
  rw [reduced_map,c,reduced_zero _ _ _ _ h,map_zero] at k
  exact k

#print axioms mass
#print axioms powers
#print axioms slice
#print axioms certified
#print axioms packed
#print axioms upto
#print axioms readPoly
#print axioms packed_eq
#print axioms upto_map
#print axioms upto_scale
#print axioms reduced
#print axioms reduced_map
#print axioms reduced_scale
#print axioms reduced_zero
#print axioms Scaling.read

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
