module

public import OrderedB.Substitution

/-! Deleting a single correction already misses every generic ordered fibre. The old two-row output depends on only 29 scalars. -/
@[expose] public section
namespace MultiplicationBudget.OrderedB
open Filter Topology Polynomial
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 2000000

abbrev MP (n : ℕ) := MvPolynomial (Fin n) ℚ

def values {R : Type*} [CommRing R] (p : R[X]) (i : Fin 31) := p.coeff i.val

open MvPolynomial in
lemma rational_relation {m n : ℕ} (hm : m < n) (T : Fin n → MP m) :
    ∃ q : MP n, q ≠ 0 ∧ MvPolynomial.aeval T q = 0 := by
  have dep : ¬ AlgebraicIndependent ℚ T := by
    intro h
    have hh := h.cardinalMk_le_trdeg
    simp [MP] at hh
    exact (not_le.mpr hm) hh
  rw [algebraicIndependent_iff_injective_aeval] at dep
  unfold Function.Injective at dep
  push Not at dep
  obtain ⟨p,q,h,hn⟩ := dep
  exact ⟨p-q,sub_ne_zero.mpr hn,by rw [map_sub,h,sub_self]⟩

open MvPolynomial in
theorem family_relation {m n : ℕ} (hm : m < n) (T : Fin n → MP m) :
    ∃ q : MP n, q ≠ 0 ∧ ∀ {K : Type*} [CommRing K] [Algebra ℚ K]
      (x : Fin m → K), MvPolynomial.aeval (fun i => MvPolynomial.aeval x (T i)) q = 0 := by
  obtain ⟨q,hq,he⟩ := rational_relation hm T
  refine ⟨q,hq,fun {K} _ _ x => ?_⟩
  have hv := congrArg (MvPolynomial.aeval x) he
  rw [MvPolynomial.comp_aeval_apply,map_zero] at hv
  exact hv

theorem any_thirty (idx : Fin 30 → Fin 31) :
    ∃ q : MP 30, q ≠ 0 ∧ ∀ {K : Type*} [CommRing K] [Algebra ℚ K] [Nontrivial K]
      (z : Rest K) (u v : K), old z u v →
      MvPolynomial.aeval (fun i => values (Y z u v) (idx i)) q = 0 := by
  let Z : Rest (MP 29) := MvPolynomial.X
  let T := fun i => values (oldOutput Z) (idx i)
  obtain ⟨q,hq,he⟩ := family_relation (by decide : 29 < 30) T
  refine ⟨q,hq,?_⟩
  intro K _ _ _ z u v h
  obtain ⟨rfl,rfl⟩ := (old_iff z u v).mp h
  have h' (i : Fin 30) : MvPolynomial.aeval z (T i) = values (oldOutput z) (idx i) := by
    let f := (MvPolynomial.aeval z : MP 29 →ₐ[ℚ] K).toRingHom
    have hf : f ∘ Z = z := funext (fun j => MvPolynomial.aeval_X z j)
    change f ((oldOutput Z).coeff _) = _
    rw [← coeff_map,map_oldOutput,hf,values]
  have e := he z
  simp_rw [h'] at e
  exact e

def oneSlot {R : Type*} [CommRing R] (left : Bool) (z : Rest R) (a : R) : R[X] :=
  if left then Y z (section2 z) a else Y z a (section1 z)

lemma map_oneSlot {R S : Type*} [CommRing R] [CommRing S] [Nontrivial R]
    (f : R →+* S) (left : Bool) (z : Rest R) (a : R) :
    (oneSlot left z a).map f = oneSlot left (f ∘ z) (f a) := by
  cases left <;> simp only [oneSlot,Bool.false_eq_true,↓reduceIte,
    section2,section1,map_Y,map_neg,map_e1,map_e2,map_zero]

theorem one_constraint (left : Bool) :
    ∃ q : MP 31, q ≠ 0 ∧ ∀ {K : Type*} [CommRing K] [Algebra ℚ K]
      (z : Rest K) (a : K), MvPolynomial.aeval (values (oneSlot left z a)) q = 0 := by
  let Z : Rest (MP 30) := fun i => MvPolynomial.X (Fin.succ i)
  let A : MP 30 := MvPolynomial.X 0
  let T := values (oneSlot left Z A)
  obtain ⟨q,hq,he⟩ := family_relation (by decide : 30 < 31) T
  refine ⟨q,hq,fun {K} _ _ z a => ?_⟩
  let x : Fin 30 → K := Fin.cons a z
  let f := (MvPolynomial.aeval x : MP 30 →ₐ[ℚ] K).toRingHom
  have hf : f ∘ Z = z := by
    funext i
    change MvPolynomial.aeval x (MvPolynomial.X i.succ) = _
    rw [MvPolynomial.aeval_X]
    exact Fin.cons_succ _ _ _
  have ha : f A = a := by
    change MvPolynomial.aeval x (MvPolynomial.X 0) = _
    rw [MvPolynomial.aeval_X]
    rfl
  have h' (i : Fin 31) : MvPolynomial.aeval x (T i) = values (oneSlot left z a) i := by
    change f ((oneSlot left Z A).coeff _) = _
    rw [← coeff_map,map_oneSlot,hf,ha,values]
  have e := he x
  simp_rw [h'] at e
  exact e

theorem generic_exclusion :
    ∃ q : MP 31, q ≠ 0 ∧ ∀ {K : Type*} [CommRing K] [Algebra ℚ K] [Nontrivial K]
      (z : Rest K) (u v : K),
      MvPolynomial.aeval (values (Y z u v)) q ≠ 0 → e2 z u v ≠ 0 ∧ e1 z u v ≠ 0 := by
  obtain ⟨p,hp,fp⟩ := one_constraint true
  obtain ⟨q,hq,fq⟩ := one_constraint false
  refine ⟨p*q,mul_ne_zero hp hq,fun {K} _ _ _ z u v h => ?_⟩
  rw [map_mul] at h
  obtain ⟨h₂,h₁⟩ := free_origin z u v
  constructor
  · intro h₀
    rw [h₀,eq_comm,add_eq_zero_iff_neg_eq] at h₂
    apply left_ne_zero_of_mul h
    rw [← h₂]
    exact fp z v
  · intro h₀
    rw [h₀,eq_comm,add_eq_zero_iff_neg_eq] at h₁
    apply right_ne_zero_of_mul h
    rw [← h₁]
    exact fq z u

end
end MultiplicationBudget.OrderedB
