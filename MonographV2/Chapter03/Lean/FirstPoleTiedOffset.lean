import FirstPoleTiedTests

/-! The last constant occurs affinely in every row, including after the two separate rescalings. A pole admits an integral point whose constant coordinate is one. -/
namespace MultiplicationBudget.BReflection.Balanced
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 4500000


open IsLocalRing
def part (d : ℕ) (j : Fin 11) := (terms j).filter fun t => decide (t.e 8=d)

def fragment {K : Type*} [CommRing K] (R S : K) (w : Fin 11 → K) (d : ℕ) (j : Fin 11) :=
  ((part d j).map (liftTerm R S w)).sum

theorem fragment_map {K F : Type*} [CommRing K] [CommRing F]
    (φ : K →+* F) (R S : K) (w : Fin 11 → K) (d : ℕ) (j : Fin 11) :
    φ (fragment R S w d j)=fragment (φ R) (φ S) (φ ∘ w) d j := by
  simp only [fragment,map_list_sum,List.map_map,Function.comp_def,liftTerm_map]

theorem fragment_plain {K : Type*} [CommRing K] (w : Fin 11 → K) (d : ℕ) (j : Fin 11) :
    fragment 1 1 w d j=evalTerms (part d j) w := by
  unfold fragment evalTerms
  congr 1
  apply List.map_congr_left
  intro t _
  simp [liftTerm]

theorem separate {K : Type*} [CommRing K] (R S c : K) (w : Fin 11 → K) (j : Fin 11) :
    liftRow R S (clearVec 1 c w) j=fragment R S w 0 j+c*fragment R S w 1 j := by
  have f (l : List Term) (h : ∀ t∈l,t.e 8≤1) :
      (l.map (liftTerm R S (clearVec 1 c w))).sum=
        ((l.filter fun t => decide (t.e 8=0)).map (liftTerm R S w)).sum+
        c*((l.filter fun t => decide (t.e 8=1)).map (liftTerm R S w)).sum := by
    induction l with
    | nil => simp
    | cons t l ih =>
      have g : t.e 8≤1 := h t List.mem_cons_self
      have e : liftTerm R S (clearVec 1 c w) t=c^(t.e 8)*liftTerm R S w t := by
        rw [liftTerm,clear_value,one_pow,one_mul,liftTerm]
        ring
      rw [List.map_cons,List.sum_cons,e,ih (fun u hu => h u (List.mem_cons_of_mem _ hu))]
      rcases (show t.e 8=0 ∨ t.e 8=1 by omega) with q|q <;> simp [q] <;> ring
  refine f (terms j) ?_
  intro t ht
  have a := (terms_valid j t ht).2.2.2.2
  split at a <;> omega

variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {V : Valuation K Γ} {z : Fin 11 → K} {h s : Bool} {R S : K}

def affinePoint (z : Fin 11 → K) := clearVec 1 (z 8)⁻¹ z

theorem c_unit (d : z 8≠0) : affinePoint z 8=1 := inv_mul_cancel₀ d

theorem restore (d : z 8≠0) : clearVec 1 (z 8) (affinePoint z)=z := by
  funext i
  fin_cases i <;> try rfl
  · change 1*(1*z 7)=z 7;rw [one_mul,one_mul]
  change z 8*affinePoint z 8=z 8
  rw [c_unit d,mul_one]

theorem Chart.integral (p : Chart V h s R S z) (hu : V (z 7)≤1) (hc : 1<V (z 8)) :
    ∀ i,V (affinePoint z i)≤1 := by
  have n : z 8≠0 := (map_ne_zero V).mp (zero_lt_one.trans hc).ne'
  intro i
  by_cases a : i=7
  · subst i;change V (1*z 7)≤1;rw [one_mul];exact hu
  by_cases b : i=8
  · subst i;rw [c_unit n,map_one]
  have eq : affinePoint z i=z i := by
    fin_cases i <;> first | rfl | exact (a rfl).elim | exact (b rfl).elim
  rw [eq]
  exact p.bound i a b

theorem picture_finite (hu : V (z 7)≤1) (hc : 1<V (z 8)) :
    picture V z=ground V ∘ affinePoint z := by
  simp only [picture,poleDiv,affinePoint,hu,not_le.mpr hc,ite_true,ite_false]

theorem Chart.affine (p : Chart V h s R S z) (hc : 1<V (z 8)) (j : Fin 11) :
    fragment R S (affinePoint z) 0 j+z 8*fragment R S (affinePoint z) 1 j=0 := by
  rw [←separate,restore ((map_ne_zero V).mp (zero_lt_one.trans hc).ne'),p.eq]

#print axioms fragment_map
#print axioms fragment_plain
#print axioms separate
#print axioms c_unit
#print axioms restore
#print axioms Chart.integral
#print axioms picture_finite
#print axioms Chart.affine
end
end MultiplicationBudget.BReflection.Balanced
