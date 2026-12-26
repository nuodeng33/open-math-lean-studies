module
public import BReflection.TransferWideSoundness
public import Mathlib.Algebra.DualNumber
public import Mathlib.Tactic.Ring

/-! The square-zero and unit-ideal reductions of Section 3.6.
The directions live in a dual-number ring over an arbitrary residue
algebra. The remaining slots keep their given values. -/
@[expose] public section
namespace MultiplicationBudget.BReflection.TransferWide.Reduction
open DualNumber
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 17000

def weight (d : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | n+1, i, k => (if d i then 1 else 0)*(k%32) + weight d n (i+1) (k/32)

abbrev Terms := List (ℕ × ℕ)

def homogeneous (d : ℕ → Bool) (n e : ℕ) (p : Terms) : Bool :=
  p.all fun t => weight d n 0 t.1 == e

variable {K : Type} [CommRing K] (d : ℕ → Bool) (x : ℕ → K)

def jet (i : ℕ) : K[ε] :=
  ε^(if d i then 1 else 0 : ℕ) * algebraMap K K[ε] (x i)

theorem monomial : ∀ n i k,
    evalMKey (jet d x) n i k = ε^(weight d n i k)*algebraMap K K[ε] (evalMKey x n i k)
  | 0,_,_ => by simp [evalMKey,weight]
  | n+1,i,k => by
    rw [evalMKey,evalMKey,jet,monomial n (i+1) (k/32),weight,pow_add,pow_mul,
      mul_pow,map_mul,map_pow]
    ring

theorem homogeneous_jet (n e : ℕ) : ∀ p : Terms, homogeneous d n e p=true →
    evalSPoly n (jet d x) p=ε^e*algebraMap K K[ε] (evalSPoly n x p)
  | [],_ => by simp [evalSPoly]
  | (k,c)::ts,h => by
    simp only [homogeneous,List.all_cons,Bool.and_eq_true,beq_iff_eq] at h
    rw [evalSPoly,evalSPoly,homogeneous_jet n e ts h.2,monomial,h.1,map_add,map_mul,
      map_natCast]
    ring

theorem homogeneous_zero (n : ℕ) (p : Terms) (e : ℕ) (hd : homogeneous d n e p=true)
    (hz : evalSPoly n x p=0 ∨ 2≤e) : evalSPoly n (jet d x) p=0 := by
  rw [homogeneous_jet d x n e p hd]
  rcases hz with he|he
  · rw [he,map_zero,mul_zero]
  · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le he
    rw [pow_add,pow_two,DualNumber.eps_mul_eps,zero_mul,zero_mul]

theorem jet_zero (i : ℕ) (hi : d i=true) (h : jet d x i=0) : x i=0 := by
  have he := congrArg TrivSqZeroExt.snd h
  simpa [jet,hi,DualNumber.snd_mul,TrivSqZeroExt.algebraMap_eq_inl] using he

variable {p n fuel : ℕ} {orig : List ℕ}

def generators (p n fuel : ℕ) (orig : List ℕ) : Set (MvPolynomial (Fin n) (ZMod p)) :=
  {g | ∃ raw ∈ orig, g=spolyToMvPoly p n (unpackSPoly fuel raw)}

theorem specialize [Algebra (ZMod p) K]
    (ha : ∀ u∈orig, evalSPoly n x (unpackSPoly fuel u)=0)
    (f : MvPolynomial (Fin n) (ZMod p)) (hf : f ∈ Ideal.span (generators p n fuel orig)) :
    MvPolynomial.aeval (fun i : Fin n => x i.val) f=0 := by
  let φ : MvPolynomial (Fin n) (ZMod p) →ₐ[ZMod p] K := MvPolynomial.aeval (fun i : Fin n => x i.val)
  have h : Ideal.span (generators p n fuel orig) ≤ RingHom.ker φ.toRingHom := by
    apply Ideal.span_le.mpr
    rintro g ⟨u,hu,rfl⟩
    change MvPolynomial.aeval (fun i : Fin n => x i.val) (spolyToMvPoly p n _) = 0
    rw [aeval_spolyToMvPoly,ha u hu]
  exact h hf

theorem unit_exclusion [Nontrivial K] [Algebra (ZMod p) K]
    (ha : ∀ u∈orig, evalSPoly n x (unpackSPoly fuel u)=0)
    (hf : (1 : MvPolynomial (Fin n) (ZMod p)) ∈ Ideal.span (generators p n fuel orig)) :
    False := by
  have hz := specialize x ha 1 hf
  rw [map_one] at hz
  exact one_ne_zero hz

theorem direction_zero [Algebra (ZMod p) K]
    (ha : ∀ u∈orig, ∃ e, homogeneous d n e (unpackSPoly fuel u)=true ∧
      (evalSPoly n x (unpackSPoly fuel u)=0 ∨ 2≤e))
    (j : Fin n) (hj : d j.val=true)
    (hf : MvPolynomial.X j ∈ Ideal.span (generators p n fuel orig)) : x j.val=0 := by
  have hv (u : ℕ) (hu : u∈orig) : evalSPoly n (jet d x) (unpackSPoly fuel u)=0 := by
    obtain ⟨e,hd,hz⟩ := ha u hu
    exact homogeneous_zero d x _ _ e hd hz
  have he := specialize (jet d x) hv _ hf
  rw [MvPolynomial.aeval_X] at he
  exact jet_zero d x _ hj he

def degreeRow (d : ℕ → Bool) (n fuel u : ℕ) :=
  homogeneous d n 0 (unpackSPoly fuel u) || homogeneous d n 1 (unpackSPoly fuel u)

theorem directions [Algebra (ZMod p) K]
    (hs : (orig.take 11).all (degreeRow d n fuel)=true)
    (ht : (orig.drop 11).all (fun u => homogeneous d n 2 (unpackSPoly fuel u))=true)
    (ha : ∀ u∈orig.take 11, evalSPoly n x (unpackSPoly fuel u)=0)
    (j : Fin n) (hj : d j.val=true)
    (hf : MvPolynomial.X j ∈ Ideal.span (generators p n fuel orig)) : x j.val=0 := by
  refine direction_zero d x ?_ j hj hf
  · intro u hu
    rw [←List.take_append_drop 11 orig,List.mem_append] at hu
    rcases hu with h|h
    · have e := List.all_eq_true.mp hs u h
      rw [degreeRow,Bool.or_eq_true] at e
      exact e.elim (fun hd => ⟨0,hd,Or.inl (ha u h)⟩) (fun hd => ⟨1,hd,Or.inl (ha u h)⟩)
    · exact ⟨2,List.all_eq_true.mp ht u h,Or.inr (le_refl _)⟩

#print axioms directions
#print axioms homogeneous_jet
#print axioms unit_exclusion
#print axioms direction_zero
end
end MultiplicationBudget.BReflection.TransferWide.Reduction
