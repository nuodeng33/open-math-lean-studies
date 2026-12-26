module
public import DropUnion.ActualFifthPrefix
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section

def normPrefixPoly6 (s : Rank32.Shape) (u : Fin 25 → ℝ) : Submodule ℝ ℝ[X] :=
  Submodule.span ℝ {P | ∃ i : Fin 8,i.val < 6 ∧ P=normPolyBasis25 s u i}

def normPrefixProd6 (s : Rank32.Shape) (u : Fin 25 → ℝ) : Submodule ℝ ℝ[X] :=
  Submodule.span ℝ {P | ∃ a∈normPrefixPoly6 s u,∃ b∈normPrefixPoly6 s u,P=a*b}

lemma np_mem (s : Rank32.Shape) (u : Fin 25 → ℝ) (i : Fin 8) (hi : i.val < 6) :
    normPolyBasis25 s u i∈normPrefixPoly6 s u := Submodule.subset_span ⟨i,hi,rfl⟩

lemma np_mul_mem (s : Rank32.Shape) (u : Fin 25 → ℝ) {a b : ℝ[X]}
    (ha : a∈normPrefixPoly6 s u) (hb : b∈normPrefixPoly6 s u) : a*b∈normPrefixProd6 s u :=
  Submodule.subset_span ⟨a,ha,b,hb,rfl⟩

lemma np_le_prod (s : Rank32.Shape) (u : Fin 25 → ℝ) :
    normPrefixPoly6 s u≤normPrefixProd6 s u := by
  intro a ha
  have h1 : (1:ℝ[X])∈normPrefixPoly6 s u := by
    have h := np_mem s u 0 (by decide)
    cases s <;> exact h
  simpa using np_mul_mem s u ha h1

def normX (s : Rank32.Shape) (u : Fin 25 → ℝ) := normPolyBasis25 s u 1
def normS (s : Rank32.Shape) (u : Fin 25 → ℝ) := normPolyBasis25 s u 2
def normQ (s : Rank32.Shape) (u : Fin 25 → ℝ) := normPolyBasis25 s u 3
def normH (s : Rank32.Shape) (u : Fin 25 → ℝ) := normPolyBasis25 s u 4
def normT (s : Rank32.Shape) (u : Fin 25 → ℝ) := normPolyBasis25 s u 5

def normLower3 (s : Rank32.Shape) (u : Fin 25 → ℝ) (a b c : ℝ) :=
  C a*normX s u+C b*normS s u+C c*normQ s u

lemma normLower3_mem (s : Rank32.Shape) (u : Fin 25 → ℝ) (a b c : ℝ) :
    normLower3 s u a b c∈normPrefixPoly6 s u := by
  unfold normLower3
  rw [←poly_smul,←poly_smul,←poly_smul]
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (np_mem s u 1 (by decide)))
    (Submodule.smul_mem _ _ (np_mem s u 2 (by decide)))) (Submodule.smul_mem _ _ (np_mem s u 3 (by decide)))

def highPartner (s : Rank32.Shape) (u : Fin 25 → ℝ) : ℝ[X] :=
  match s with
  | .square16 => 0
  | .product20 => normT s u+normLower3 s u (u 16) (u 17) (u 18)+C (u 19)*normH s u
  | .product24 => normH s u+normLower3 s u (u 17) (u 18) (u 19)

def highShift (s : Rank32.Shape) (u : Fin 25 → ℝ) : ℝ[X] :=
  match s with
  | .square16 => 0
  | .product20 | .product24 => normLower3 s u (u 20) (u 21) (u 22)+
    C (u 23)*normH s u+C (u 24)*normT s u

lemma highPartner_mem (s : Rank32.Shape) (u : Fin 25 → ℝ) :
    highPartner s u∈normPrefixPoly6 s u := by
  cases s
  · exact Submodule.zero_mem _
  · unfold highPartner normT normH
    rw [←poly_smul]
    exact Submodule.add_mem _ (Submodule.add_mem _ (np_mem _ _ 5 (by decide)) (normLower3_mem _ _ _ _ _))
      (Submodule.smul_mem _ _ (np_mem _ _ 4 (by decide)))
  · exact Submodule.add_mem _ (np_mem _ _ 4 (by decide)) (normLower3_mem _ _ _ _ _)

lemma highShift_mem (s : Rank32.Shape) (u : Fin 25 → ℝ) :
    highShift s u∈normPrefixPoly6 s u := by
  cases s
  · exact Submodule.zero_mem _
  all_goals
    unfold highShift normH normT
    rw [←poly_smul,←poly_smul]
    exact Submodule.add_mem _ (Submodule.add_mem _ (normLower3_mem _ _ _ _ _) (Submodule.smul_mem _ _ (np_mem _ _ 4 (by decide))))
      (Submodule.smul_mem _ _ (np_mem _ _ 5 (by decide)))

lemma normFifth_memProd (s : Rank32.Shape) (u : Fin 25 → ℝ) (hs : s≠.square16) :
    normPolyBasis25 s u 6∈normPrefixProd6 s u := by
  have hH : normH s u∈normPrefixPoly6 s u := np_mem _ _ 4 (by decide)
  have hT : normT s u∈normPrefixPoly6 s u := np_mem _ _ 5 (by decide)
  cases s
  · exact (hs rfl).elim
  · have hprod := np_mul_mem .product20 u
      (Submodule.add_mem _ hH (normLower3_mem _ _ (u 9) (u 10) (u 11)))
      (Submodule.add_mem _ (Submodule.add_mem _ hT (normLower3_mem _ _ (u 12) (u 13) (u 14)))
        (show C (u 15)*normH .product20 u∈normPrefixPoly6 .product20 u from by
          rw [←poly_smul]; exact Submodule.smul_mem _ _ hH))
    convert hprod using 1
    change (normH .product20 u+C (u 9)*normX .product20 u+C (u 10)*normS .product20 u+C (u 11)*normQ .product20 u)*
      (normT .product20 u+C (u 12)*normX .product20 u+C (u 13)*normS .product20 u+C (u 14)*normQ .product20 u+C (u 15)*normH .product20 u) = _
    unfold normLower3
    ring
  · have hprod := np_mul_mem .product24 u
      (Submodule.add_mem _ (Submodule.add_mem _ hT (normLower3_mem _ _ (u 9) (u 10) (u 11)))
        (show C (u 12)*normH .product24 u∈normPrefixPoly6 .product24 u from by
          rw [←poly_smul]; exact Submodule.smul_mem _ _ hH))
      (Submodule.add_mem _ (Submodule.add_mem _ hT (normLower3_mem _ _ (u 13) (u 14) (u 15)))
        (show C (u 16)*normH .product24 u∈normPrefixPoly6 .product24 u from by
          rw [←poly_smul]; exact Submodule.smul_mem _ _ hH))
    convert hprod using 1
    change (normT .product24 u+C (u 9)*normX .product24 u+C (u 10)*normS .product24 u+C (u 11)*normQ .product24 u+C (u 12)*normH .product24 u)*
      (normT .product24 u+C (u 13)*normX .product24 u+C (u 14)*normS .product24 u+C (u 15)*normQ .product24 u+C (u 16)*normH .product24 u) = _
    unfold normLower3
    ring

lemma normLast_high (s : Rank32.Shape) (u : Fin 25 → ℝ) (hs : s≠.square16) :
    normPolyBasis25 s u 7=(normPolyBasis25 s u 6+highShift s u)*highPartner s u := by
  cases s
  · exact (hs rfl).elim
  · change (normT .product20 u+C (u 16)*normX .product20 u+C (u 17)*normS .product20 u+C (u 18)*normQ .product20 u+C (u 19)*normH .product20 u)*
      (normPolyBasis25 .product20 u 6+C (u 20)*normX .product20 u+C (u 21)*normS .product20 u+C (u 22)*normQ .product20 u+C (u 23)*normH .product20 u+C (u 24)*normT .product20 u) = _
    unfold highShift highPartner normLower3
    ring
  · change (normH .product24 u+C (u 17)*normX .product24 u+C (u 18)*normS .product24 u+C (u 19)*normQ .product24 u)*
      (normPolyBasis25 .product24 u 6+C (u 20)*normX .product24 u+C (u 21)*normS .product24 u+C (u 22)*normQ .product24 u+C (u 23)*normH .product24 u+C (u 24)*normT .product24 u) = _
    unfold highShift highPartner normLower3
    ring

/-- Algebraic identity used in the actual higher-to-lower pivot collapse. The V²
membership is derived from legal original gate factors; no arbitrary annihilator premise. -/
theorem higher_last_product_relation (s : Rank32.Shape) (u : Fin 25 → ℝ) (hs : s≠.square16)
    {c d : ℝ} {v w : ℝ[X]} (hv : v∈normPrefixPoly6 s u) (hw : w∈normPrefixPoly6 s u) :
    C c*(normPolyBasis25 s u 7+w+C d*normPolyBasis25 s u 6) -
      (C c*normPolyBasis25 s u 6+v)*highPartner s u ∈ normPrefixProd6 s u := by
  rw [normLast_high s u hs]
  have he : C c*((normPolyBasis25 s u 6+highShift s u)*highPartner s u+w+C d*normPolyBasis25 s u 6) -
      (C c*normPolyBasis25 s u 6+v)*highPartner s u =
    C c*(highShift s u*highPartner s u)+C c*w+C (c*d)*normPolyBasis25 s u 6 -
      v*highPartner s u := by simp only [map_mul]; ring
  rw [he,←poly_smul,←poly_smul,←poly_smul]
  exact Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.smul_mem _ _ (np_mul_mem s u (highShift_mem s u) (highPartner_mem s u)))
    (Submodule.smul_mem _ _ (np_le_prod s u hw)))
    (Submodule.smul_mem _ _ (normFifth_memProd s u hs)))
    (np_mul_mem s u hv (highPartner_mem s u))

#print axioms higher_last_product_relation
end
end MultiplicationBudget.DropUnion
