module
public import AffineB.Embeddings

/-! Independent labels and the coordinate field of an actual square map.
The field generators are the original polynomial images. -/
@[expose] public section
namespace MF25.BGenericSquare
open MultiplicationBudget OrderedB AffineB
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000
variable {m : ℕ}

abbrev P (m : ℕ) := MvPolynomial (Fin m) ℚ
abbrev L (m : ℕ) := FractionRing (P m)
def vars (m : ℕ) : Fin m → L m := algebraMap (P m) (L m) ∘ MvPolynomial.X
def labels (f : Fin m → P m) := algebraMap (P m) (L m) ∘ f
def K (f : Fin m → P m) := IntermediateField.adjoin ℚ (Set.range (labels f))
def gen (f : Fin m → P m) (i : Fin m) : K f :=
  ⟨labels f i,IntermediateField.subset_adjoin _ _ (Set.mem_range_self i)⟩
def pointEval {E : Type} [CommRing E] [Algebra ℚ E] (f : Fin m → P m) (x : Fin m → E) :=
  fun i => MvPolynomial.aeval x (f i)

theorem labels_independent (f : Fin m → P m) (hf : AlgebraicIndependent ℚ f) :
    AlgebraicIndependent ℚ (labels f) :=
  hf.map' (f:=IsScalarTower.toAlgHom ℚ (P m) (L m)) (IsFractionRing.injective _ _)

theorem gen_independent (f : Fin m → P m) (hf : AlgebraicIndependent ℚ f) :
    AlgebraicIndependent ℚ (gen f) :=
  AlgebraicIndependent.of_comp (K f).val (labels_independent f hf)

theorem eval_under {E : Type} [CommRing E] [Algebra ℚ E] (g : L m →ₐ[ℚ] E) (p : P m) :
    g (algebraMap (P m) (L m) p) = MvPolynomial.aeval (g ∘ vars m) p := by
  have h : g.comp (IsScalarTower.toAlgHom ℚ (P m) (L m)) = MvPolynomial.aeval (g ∘ vars m) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [MvPolynomial.aeval_X]
    rfl
  exact DFunLike.congr_fun h p

theorem labels_eq (f : Fin m → P m) : labels f = Square.output f :=
  funext fun i => eval_under (AlgHom.id ℚ (L m)) (f i)

theorem K_eq (f : Fin m → P m) : K f = Square.K f := by
  rw [K,Square.K,labels_eq]

theorem target_finite (f : Fin m → P m) (hf : AlgebraicIndependent ℚ f) :
    Module.Finite (K f) (L m) := by
  rw [K_eq]
  exact Square.finite f hf

/-- A square polynomial map that gives independent outputs also
requires independent inputs. This applies over coefficient fields
enlarged by the pencil parameter. -/
theorem preimage_independent {k E : Type} [Field k] [Field E] [Algebra k E]
    (x : Fin m → E) (f : Fin m → MvPolynomial (Fin m) k)
    (h : AlgebraicIndependent k (fun i => MvPolynomial.aeval x (f i))) :
    AlgebraicIndependent k x := by
  have hf : AlgebraicIndependent k f :=
    AlgebraicIndependent.of_comp (MvPolynomial.aeval x) h
  have hb := hf.isTranscendenceBasis_of_trdeg_le_of_finite
    (IsTranscendenceBasis.mvPolynomial (Fin m) k).cardinalMk_eq_trdeg.symm.le
  let A := Algebra.adjoin k (Set.range f)
  have : Algebra.IsAlgebraic A (MvPolynomial (Fin m) k) := hb.isAlgebraic
  apply algebraicIndependent_iff.mpr
  intro g hg
  by_contra hn
  obtain ⟨r,hr,hd⟩ := (Algebra.IsAlgebraic.isAlgebraic (R:=A) g).exists_ne_zero_dvd
    (mem_nonZeroDivisors_iff_ne_zero.mpr hn)
  have hm : r.val ∈ Algebra.adjoin k (Set.range f) := r.property
  rw [Algebra.adjoin_range_eq_range_aeval] at hm
  obtain ⟨p,hp⟩ := hm
  change MvPolynomial.aeval f p = r.val at hp
  obtain ⟨q,hq⟩ := hd
  have he : MvPolynomial.aeval (fun i => MvPolynomial.aeval x (f i)) p = 0 := by
    rw [←MvPolynomial.comp_aeval_apply,hp]
    change MvPolynomial.aeval x (algebraMap A _ r) = _
    rw [hq,map_mul,hg,zero_mul]
  have hp0 : MvPolynomial.aeval f p = 0 := by rw [algebraicIndependent_iff.mp h p he,map_zero]
  exact hr (Subtype.ext (hp.symm.trans hp0))

#print axioms target_finite
#print axioms preimage_independent
end
end MF25.BGenericSquare
