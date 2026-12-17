module

public import MAISDecayTilts
public import MAISDecayPeel

@[expose] public section

/-! Actual point and unordered-pair permutation modules of S₅. -/
namespace MAIS.CosetSelection
open MAIS.Decay

abbrev TwoSet := {p : Finset (Fin 5) // p.card = 2}

instance actPairs : MulAction S5 TwoSet where
  smul s p := ⟨p.val.map s.toEmbedding, by rw [Finset.card_map,p.property]⟩
  one_smul p := by
    apply Subtype.ext
    change p.val.map (1 : S5).toEmbedding = p.val
    ext i
    simp
    change i ∈ p.val ↔ i ∈ p.val
    rfl
  mul_smul a b p := by
    apply Subtype.ext
    change p.val.map (a*b).toEmbedding = (p.val.map b.toEmbedding).map a.toEmbedding
    rw [Finset.map_map]
    rfl

section
variable (X : Type) [MulAction S5 X] [Fintype X] [DecidableEq X]

def fixedX (s : S5) : ℕ := ∑ x : X, if s • x = x then 1 else 0

theorem fixedX_inv (s : S5) : fixedX X s⁻¹ = fixedX X s := by
  unfold fixedX
  apply Finset.sum_congr rfl
  intro x _
  have h : s⁻¹ • x = x ↔ s • x = x := inv_smul_eq_iff.trans eq_comm
  simp only [h]

noncomputable def onFunctions : Representation ℂ S5 (X → ℂ) where
  toFun s := {
    toFun := fun f x => f (s⁻¹ • x)
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  map_one' := by ext f x; simp
  map_mul' := by intro s r; ext f x; simp [mul_smul]

noncomputable def permFD := FDRep.of (onFunctions X)

theorem permFD_char (s : S5) : (permFD X).character s = (fixedX X s : ℂ) := by
  change LinearMap.trace ℂ (X → ℂ) (onFunctions X s) = _
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ X),Matrix.trace,← fixedX_inv]
  unfold fixedX
  rw [Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.diag_apply,LinearMap.toMatrix_apply,Pi.basisFun_repr,Pi.basisFun_apply]
  change (Pi.single i (1:ℂ) : X → ℂ) (s⁻¹ • i) = _
  by_cases hi : s⁻¹ • i = i <;> simp [hi,Pi.single_apply]

end

def nPoint (s : S5) : ℤ := fixedX (Fin 5) s
def nPair (s : S5) : ℤ := fixedX TwoSet s

theorem order_s5 : Fintype.card S5 = 120 := by
  rw [← Finset.card_univ,← permutations_eq_univ]
  decide

set_option maxRecDepth 14000 in
set_option maxHeartbeats 3200000 in
theorem orbit_certificates :
    Fintype.card TwoSet = 10 ∧
    ∑ s ∈ permutations, nPoint s = 120 ∧
    ∑ s ∈ permutations, nPair s = 120 ∧
    ∑ s ∈ permutations, nPoint s * nPoint s = 240 ∧
    ∑ s ∈ permutations, nPair s * nPoint s = 240 ∧
    ∑ s ∈ permutations, nPair s * nPair s = 360 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,by decide⟩

#print axioms permFD_char
#print axioms orbit_certificates
end MAIS.CosetSelection
