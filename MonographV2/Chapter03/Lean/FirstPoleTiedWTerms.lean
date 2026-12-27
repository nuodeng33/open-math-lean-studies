import FirstPoleTiedScaling

/-! Taking one or two leading forms commutes with reduction when all the monomials meet the indicated bounds. -/
namespace MultiplicationBudget.BReflection.Balanced.Blowup
noncomputable section
set_option maxRecDepth 62000
set_option maxHeartbeats 8000000

open IsLocalRing
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]

def atLeast (w : Fin 11 → ℕ) (k : ℕ) (p : List Term) :=
  p.all (fun t => decide (k≤weightedNatDegree w t.e))

def starts (w : Fin 11 → ℕ) (k : ℕ) (t : Term) :=
  decide (weightedNatDegree w t.e=k)

def lowest (w : Fin 11 → ℕ) (k : ℕ) (p : List Term) := p.filter (starts w k)
def both (w v : Fin 11 → ℕ) (k l : ℕ) (p : List Term) :=
  p.filter (fun t => starts w k t && starts v l t)

def valueAt {A : Type} [CommRing A] (a b : A) (w v : Fin 11 → ℕ)
    (k l : ℕ) (z : Fin 11 → A) (t : Term) :=
  a^(weightedNatDegree w t.e-k) * b^(weightedNatDegree v t.e-l)*termEval z t

theorem take_degree {A : Type} [CommRing A] (a b : A) (w v : Fin 11 → ℕ)
    (k l : ℕ) (z y : Fin 11 → A) (h : ∀ i,y i=a^(w i)*b^(v i)*z i)
    (p : List Term) (hw : atLeast w k p=true) (hv : atLeast v l p=true) :
    evalTerms p y=a^k*b^l*(p.map (valueAt a b w v k l z)).sum := by
  unfold evalTerms
  rw [←List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  have hw' : k≤weightedNatDegree w t.e := of_decide_eq_true (List.all_eq_true.mp hw t ht)
  have hv' : l≤weightedNatDegree v t.e := of_decide_eq_true (List.all_eq_true.mp hv t ht)
  have eq : (∏ i,y i^(t.e i)) =
      a^(weightedNatDegree w t.e)*b^(weightedNatDegree v t.e)*(∏ i,z i^(t.e i)) := by
    simp only [h,mul_pow,←pow_mul,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,
      weightedNatDegree]
  change termEval y t = a^k*b^l*valueAt a b w v k l z t
  unfold valueAt termEval
  rw [eq]
  have fa := pow_add a k (weightedNatDegree w t.e-k)
  have fb := pow_add b l (weightedNatDegree v t.e-l)
  rw [Nat.add_sub_of_le hw'] at fa
  rw [Nat.add_sub_of_le hv'] at fb
  rw [fa,fb]
  ring

theorem read_both {A F : Type} [CommRing A] [CommRing F]
    (φ : A →+* F) (a b : A) (ha : φ a=0) (hb : φ b=0)
    (w v : Fin 11 → ℕ) (k l : ℕ) (z : Fin 11 → A) (p : List Term)
    (hw : atLeast w k p=true) (hv : atLeast v l p=true) :
    φ (p.map (valueAt a b w v k l z)).sum=evalTerms (both w v k l p) (φ ∘ z) := by
  unfold atLeast at hw hv
  induction p with
  | nil => exact map_zero φ
  | cons t p ih =>
    rw [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hw hv
    rw [List.map_cons,List.sum_cons,map_add,ih hw.2 hv.2]
    unfold valueAt
    rw [map_mul,map_mul,map_pow,map_pow,ha,hb,termEval_map]
    by_cases he : weightedNatDegree w t.e=k
    · by_cases hf : weightedNatDegree v t.e=l
      · simp [both,starts,he,hf,evalTerms]
      have h' : weightedNatDegree v t.e-l≠0 := by omega
      simp [both,starts,he,hf,zero_pow h',evalTerms]
    have h' : weightedNatDegree w t.e-k≠0 := by omega
    simp [both,starts,he,zero_pow h',evalTerms]

theorem two (V : Valuation K Γ) (w v : Fin 11 → ℕ) (k l : ℕ)
    (a b : K) (na : a≠0) (nb : b≠0) (ha : V a<1) (hb : V b<1)
    (z : Fin 11 → V.valuationSubring) (y : Fin 11 → K)
    (h : ∀ i,y i=a^(w i)*b^(v i)*(z i:K))
    (p : List Term) (hw : atLeast w k p=true) (hv : atLeast v l p=true)
    (e : evalTerms p y=0) :
    evalTerms (both w v k l p) (residue V.valuationSubring ∘ z)=0 := by
  let A := V.valuationSubring
  let u : A := ⟨a,ha.le⟩
  let t : A := ⟨b,hb.le⟩
  have hu : residue A u=0 := (residue_eq_zero_iff _).mpr
    ((Valuation.mem_maximalIdeal_iff K V).mpr ha)
  have ht : residue A t=0 := (residue_eq_zero_iff _).mpr
    ((Valuation.mem_maximalIdeal_iff K V).mpr hb)
  rw [←read_both (residue A) u t hu ht w v k l z p hw hv]
  rw [take_degree a b w v k l (A.subtype ∘ z) y h p hw hv] at e
  have ez := (mul_eq_zero.mp e).resolve_left (mul_ne_zero (pow_ne_zero _ na) (pow_ne_zero _ nb))
  have h0 : (p.map (valueAt u t w v k l z)).sum=0 := by
    apply A.subtype_injective
    simp only [map_list_sum,List.map_map,Function.comp_def,valueAt,map_mul,map_pow,
      termEval_map,map_zero]
    exact ez
  rw [h0,map_zero]

theorem one (V : Valuation K Γ) (w : Fin 11 → ℕ) (k : ℕ)
    (a : K) (na : a≠0) (ha : V a<1)
    (z : Fin 11 → V.valuationSubring) (y : Fin 11 → K)
    (h : ∀ i,y i=a^(w i)*(z i:K))
    (p : List Term) (hw : atLeast w k p=true) (e : evalTerms p y=0) :
    evalTerms (lowest w k p) (residue V.valuationSubring ∘ z)=0 := by
  let v : Fin 11 → ℕ := fun _ => 0
  have h0 : atLeast v 0 p=true := by
    apply List.all_eq_true.mpr
    intro t _
    exact decide_eq_true (Nat.zero_le _)
  have h1 := two V w v k 0 a a na na ha ha z y
    (fun i => by rw [h];simp [v]) p hw h0 e
  have hv (t : Term) : starts v 0 t=true := by simp [starts,v,weightedNatDegree]
  simpa only [both,lowest,hv,Bool.and_true] using h1

#print axioms take_degree
#print axioms read_both
#print axioms two
#print axioms one
end
end MultiplicationBudget.BReflection.Balanced.Blowup
