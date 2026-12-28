import OrbitZeroAffine

/-! Encode the entire affine image by fewer real polynomial parameters
than output rows. The relation also holds on its Euclidean closure. -/

namespace MF25.OrbitZero
open Polynomial StructureCompetition.PrefixFamilies
open scoped Polynomial
noncomputable section

set_option maxHeartbeats 900000
abbrev Param (r : ℕ) := MvPolynomial (Fin r) ℝ
variable {r : ℕ} {P : ℝ[X] → Prop}

def knob (r i : ℕ) : Param r :=
  if h : i < r then MvPolynomial.X ⟨i,h⟩ else 0

lemma read_knob (v : Fin r → ℝ) (i : ℕ) (h : i < r) :
    MvPolynomial.eval v (knob r i) = v ⟨i,h⟩ := by
  simp [knob,h]

lemma small_code (a b : Param r) (f : ℕ → Param r)
    {T : Set (VectorAt r)}
    (cover : ∀ x ∈ T, ∃ (p : ℝ[X]) (v : Fin r → ℝ), p.natDegree ≤ r ∧
      (∀ i ≤ r, MvPolynomial.eval v (f i) = p.coeff i) ∧
      vector r (move p (MvPolynomial.eval v a) (MvPolynomial.eval v b)) = x) :
    smallImage T := by
  let g : CoeffFamily r (r+1) := fun k =>
    a^k.val * ∑ j ∈ Finset.range (r-k.val+1),
      MvPolynomial.C ((j+k.val).choose k.val : ℝ) * f (j+k.val) * b^j
  apply (dependent_range g (Nat.lt_succ_self r)).mono
  intro x hx
  obtain ⟨p,v,hp,hf,hv⟩ := cover x hx
  refine ⟨v,?_⟩
  funext k
  rw [←hv]
  change MvPolynomial.eval v (g k) = (move p _ _).coeff k.val
  rw [move_coeff p hp]
  simp only [g,map_mul,map_pow,map_sum,MvPolynomial.eval_C]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have := Finset.mem_range.mp hj
  rw [hf _ (by omega)]

def gapPair (r u v : ℕ) (i : ℕ) : Param r :=
  if i = u ∨ i = v then 0 else if i < u then knob r (i+1)
  else if i < v then knob r i else knob r (i-1)

def unpackPair (r u v : ℕ) (q : ℝ[X]) (b : ℝ) (j : Fin r) : ℝ :=
  if j.val = 0 then b else if j.val ≤ u then q.coeff (j.val-1)
  else if j.val < v then q.coeff j.val else q.coeff (j.val+1)

lemma gapPair_eval {u v : ℕ} (huv : u < v) (hvr : v ≤ r)
    (q : ℝ[X]) (h₁ : q.coeff u = 0) (h₂ : q.coeff v = 0)
    (b : ℝ) (i : ℕ) (hi : i ≤ r) :
    MvPolynomial.eval (unpackPair r u v q b) (gapPair r u v i) = q.coeff i := by
  unfold gapPair
  split
  · next h => rcases h with rfl|rfl <;> simp [h₁,h₂]
  next hn =>
    split
    · rw [read_knob _ _ (by omega)]
      simp only [unpackPair]
      rw [ite_eq_right (by omega),ite_eq_left (by omega),Nat.add_sub_cancel]
    split
    · rw [read_knob _ _ (by omega)]
      simp only [unpackPair]
      rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega)]
    rw [read_knob _ _ (by omega)]
    simp only [unpackPair]
    rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),Nat.sub_add_cancel (by omega)]

/-- If two rows vanish, the dilation can be absorbed in the source.
Only the translation and r-1 free coefficients are needed. -/
theorem two_gaps {u v : ℕ} (huv : u < v) (hvr : v ≤ r)
    (gaps : ∀ p, P p → p.natDegree = r → p.coeff u = 0 ∧ p.coeff v = 0) :
    smallImage (image P r) := by
  apply small_code 1 (knob r 0) (gapPair r u v)
  rintro _ ⟨p,hp,hd,_,a,b,ha,rfl⟩
  obtain ⟨x,y⟩ := gaps p hp hd
  let q := p.comp (C a * X)
  have dq : q.natDegree = r := by
    unfold q
    rw [natDegree_comp,hd,natDegree_C_mul ha,natDegree_X,mul_one]
  have x' : q.coeff u = 0 := by unfold q; rw [move_scale_coeff,x,mul_zero]
  have y' : q.coeff v = 0 := by unfold q; rw [move_scale_coeff,y,mul_zero]
  let z := unpackPair r u v q (b/a)
  refine ⟨q,z,dq.le,gapPair_eval huv hvr q x' y' _,?_⟩
  have z0 : MvPolynomial.eval z (knob r 0) = b/a := by
    rw [read_knob _ _ (by omega)]
    simp [z,unpackPair]
  rw [z0,map_one,move,map_one,one_mul]
  unfold q
  rw [comp_assoc,mul_comp,C_comp,X_comp,mul_add,←map_mul,mul_div_cancel₀ _ ha]

#print axioms small_code
#print axioms two_gaps

end
end MF25.OrbitZero
