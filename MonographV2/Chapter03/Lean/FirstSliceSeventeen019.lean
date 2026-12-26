import FirstSliceNorm019

/-! A single scalar ideal of seventeen explicit norm values in the
four-parameter coefficient ring. The seventeen argument values test the
auxiliary quartic products over arbitrary residue fields. -/
namespace MultiplicationBudget.BReflection.TransferWide.System019.Cut.Seed
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
variable {R F : Type} [CommRing R] [Field F] (p : Seed R)

def testNorm (s : Fin 17) : R := p.towerNorm (p.probe s)
def normIdeal : Ideal R := Ideal.span (Set.range p.testNorm)

theorem test_inclusion : p.normIdeal ≤
    Ideal.comap (p.incl.comp p.embed) p.smallIdeal := by
  apply Ideal.span_le.mpr
  rintro _ ⟨s,rfl⟩
  change p.incl (p.embed (p.towerNorm (p.probe s))) ∈ p.smallIdeal
  unfold towerNorm
  rw [show p.embed=algebraMap R p.First from rfl,QuadraticAlgebra.algebraMap_norm_eq_mul_star,
    map_mul,show p.incl=algebraMap p.First p.Second from rfl,
    QuadraticAlgebra.algebraMap_norm_eq_mul_star]
  apply Ideal.mul_mem_right
  apply Ideal.mul_mem_right
  apply Ideal.sum_mem
  intro i _
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i,rfl⟩)

theorem norm_sufficient (h : (1:R) ∈ p.normIdeal) : (1:p.Second) ∈ p.smallIdeal := by
  have h' : (p.incl.comp p.embed) 1 ∈ p.smallIdeal := p.test_inclusion h
  rwa [map_one] at h'

theorem distinct_samples [CharP F 31] :
    Function.Injective (fun i : Fin 17 => (i.val:F)) := by
  let : Fact (Nat.Prime 31) := ⟨by decide⟩
  let φ : ZMod 31 →+* F := ZMod.castHom (dvd_refl 31) F
  have h : ∀ i j : Fin 17, (i.val:ZMod 31)=(j.val:ZMod 31) → i=j := by decide +kernel
  intro i j eq
  apply h i j
  apply φ.injective
  rw [map_natCast,map_natCast]
  exact eq

theorem no_norm_point [CharP F 31] [IsAlgClosed F] (φ : R →+* F)
    (h : (1:p.Second) ∈ p.smallIdeal) (zero : ∀ s, φ (p.testNorm s)=0) : False := by
  have he : (2:F)≠0 := by
    have e := distinct_samples (F:=F) |>.ne (show (2:Fin 17)≠0 by decide)
    change (↑(2:ℕ):F)≠↑(0:ℕ) at e
    simpa only [Nat.cast_ofNat,Nat.cast_zero] using e
  let : NeZero (2:F) := ⟨he⟩
  obtain ⟨a,b,c,d,fac⟩ := p.four_factors φ
  let q := p.valuePoly a*p.valuePoly b*(p.valuePoly c*p.valuePoly d)
  have hq : q≠0 :=
    mul_ne_zero (mul_ne_zero (p.value_ne a h) (p.value_ne b h))
      (mul_ne_zero (p.value_ne c h) (p.value_ne d h))
  apply hq
  apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (distinct_samples (F:=F))
  · intro i
    unfold q
    simp only [Polynomial.eval_mul,p.value_eval]
    exact (fac (p.probe i)).symm.trans (zero i)
  · rw [Fintype.card_fin]
    exact Nat.lt_succ_of_le (((p.value_degree a).mul (p.value_degree b)).mul
      ((p.value_degree c).mul (p.value_degree d)))

theorem norm_equivalence [Algebra (ZMod 31) R] :
    (1:p.Second) ∈ p.smallIdeal ↔ (1:R) ∈ p.normIdeal := by
  refine ⟨fun hu => ?_, p.norm_sufficient⟩
  by_contra bad
  have hn : p.normIdeal ≠ ⊤ :=
    fun e => bad (by rw [e]; exact Submodule.mem_top)
  obtain ⟨I,hI,hle⟩ := Ideal.exists_le_maximal _ hn
  let : I.IsMaximal := hI
  let K := R ⧸ I
  let : Field K := Ideal.Quotient.field I
  let L := AlgebraicClosure K
  let φ : R →+* L := (algebraMap K L).comp (Ideal.Quotient.mk I)
  let ι : ZMod 31 →+* L := φ.comp (algebraMap (ZMod 31) R)
  let : Algebra (ZMod 31) L := ι.toAlgebra
  let : Fact (Nat.Prime 31) := ⟨by decide⟩
  let : CharP L 31 := charP_of_injective_algebraMap (algebraMap (ZMod 31) L).injective 31
  apply p.no_norm_point φ hu
  intro s
  have hz : Ideal.Quotient.mk I (p.testNorm s)=0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (hle (Ideal.subset_span ⟨s,rfl⟩))
  change (algebraMap K L) (Ideal.Quotient.mk I (p.testNorm s))=0
  rw [hz,map_zero]

namespace Universal

theorem seventeen :
    (1:Poly) ∈ ideal ↔
      (1:Poly) ∈ Slice.Base.branch Slice.Base.axisWord ∧
      (1:Poly) ∈ Slice.Base.branch Slice.Base.singWord ∧
      (1:Coeff) ∈ data.normIdeal := by
  simp only [small_criterion,←data.norm_equivalence,data.four_by_twenty,solve]

#print axioms seventeen
end Universal

#print axioms test_inclusion
#print axioms distinct_samples
#print axioms no_norm_point
#print axioms norm_equivalence
end
end MultiplicationBudget.BReflection.TransferWide.System019.Cut.Seed
