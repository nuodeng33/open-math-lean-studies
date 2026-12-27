import FirstPeakScalar
import SixthBranchTrim
import FirstPeakOcticMatrix
import FirstPeakPlace
import FirstPeakWeights
import FirstPeakOcticRankAffine

/-! A scalar in the residue field is represented over the first pencil up to a fixed factor. Products and inverses of nonzero residues track their factors before reduction. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 15500000
set_option maxRecDepth 62000

namespace Return
open Tail Semilinear StagesB MF25.BGenericSquare IsLocalRing Residual PencilTwist

variable {K : Type} [Field K] [Algebra PencilField K]
    {σ : FirstEmb K} {A : ValuationSubring K} {q : FirstPlaces} {d t : K}
    {a b : ResidueField A}

def Seen (σ : FirstEmb K) (A : ValuationSubring K) (d : K) (x : ResidueField A) : Prop :=
  ∃ z : PencilSource, reads A (d*σ z) x

namespace Seen
theorem zero (σ : FirstEmb K) (A : ValuationSubring K) (d : K) : Seen σ A d 0 := by
  refine ⟨0,?_⟩
  rw [map_zero,mul_zero]
  exact .of_lt (by rw [map_zero];exact zero_lt_one)

theorem represented {u : K} (hu : A.valuation u≤1) (h : ∃ z, u=d*σ z) :
    Seen σ A d (red A u) := by
  obtain ⟨z,e⟩ := h
  refine ⟨z,?_⟩
  rw [←e]
  exact reads.of_le hu

theorem reweight (s : Seen σ A d a) (h : d=t) : Seen σ A t a := h ▸ s

theorem mul (s : Seen σ A d a) (r : Seen σ A t b) : Seen σ A (d*t) (a*b) := by
  obtain ⟨z,h⟩ := s
  obtain ⟨w,j⟩ := r
  refine ⟨z*w,?_⟩
  rw [map_mul,mul_mul_mul_comm]
  exact h.mul j

theorem sq (s : Seen σ A d a) : Seen σ A (d^2) (a^2) := by
  rw [pow_two,pow_two]
  exact s.mul s

theorem inv (s : Seen σ A d a) (n : a≠0) : Seen σ A d⁻¹ a⁻¹ := by
  obtain ⟨z,h⟩ := s
  have u := unit_read h n
  have m : (d*σ z)≠0 := A.valuation.pos_iff.mp (by rw [u];exact zero_lt_one)
  refine ⟨z⁻¹,?_⟩
  rw [map_inv₀,←mul_inv]
  have p : A.valuation (d*σ z)⁻¹≤1 := by rw [map_inv₀,u,inv_one]
  have t := (reads.of_le p).mul h
  rw [inv_mul_cancel₀ m] at t
  have f := t.2
  rw [red_one] at f
  exact ⟨p,inv_eq_of_mul_eq_one_left f.symm |>.symm⟩

theorem nonzero (s : Seen σ A d a) (n : a≠0) : d≠0 := by
  obtain ⟨z,h⟩ := s
  intro e
  have f := h.2
  rw [e,zero_mul,red_zero] at f
  exact n f.symm

theorem capture (s : Seen σ A 1 a) (hs : supports A.valuation q σ) :
    ∃ x, restrictResidue hs x=a := by
  obtain ⟨z,h⟩ := s
  rw [one_mul] at h
  obtain ⟨x,e⟩ := captures hs z h.1
  exact ⟨x,e.trans h.2⟩

theorem ratio (s : Seen σ A d a) (r : Seen σ A d b) (n : a≠0)
    (hs : supports A.valuation q σ) : ∃ x, restrictResidue hs x=a⁻¹*b :=
  (((s.inv n).mul r).reweight (inv_mul_cancel₀ (s.nonzero n))).capture hs

#print axioms zero
#print axioms represented
#print axioms mul
#print axioms sq
#print axioms inv
#print axioms nonzero
#print axioms capture
#print axioms ratio
end Seen
end Return
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet

/-! The b chart is normalized by b and by the surviving auxiliary column. Each quotient has weight one over the original residue field. This covers either orientation of the pair of triples. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 15500000
set_option maxRecDepth 62000

namespace Return
open Tail Semilinear StagesB MF25.BGenericSquare IsLocalRing Residual PencilTwist

variable {F E : Type} [Field F] [Field E]
theorem matrix_back (φ : F →+* E) {x t c u a f s g r n P Q : F}
    (m : Matrix (φ x) (φ t) (φ c) 1 (φ u) (φ a) (φ f) (φ s) 1
      (φ g) (φ r) (φ n) (φ P) (φ Q)) :
    Matrix x t c 1 u a f s 1 g r n P Q := by
  constructor
  all_goals
    apply φ.injective
    simp only [map_zero,map_one,map_add,map_sub,map_neg,map_mul,map_div₀,map_pow,map_ofNat]
  · exact m.row0
  · exact m.row1
  · exact m.row2
  · exact m.row3
  · exact m.row4
  · exact m.row5
  · exact m.row6
  · exact m.row7
  · exact m.row8
  · exact m.row9
  · exact m.row10

variable {K : Type} [Field K] [Algebra PencilField K]
    {σ : FirstEmb K} {A : ValuationSubring K} {q : FirstPlaces} {U V : K}
    {x t c u a f s b g r n P Q : ResidueField A}

structure Origin (σ : FirstEmb K) (A : ValuationSubring K) (U V : K)
    (x t c u a f s b g r n P Q : ResidueField A) : Prop where
  X : Seen σ A 1 x
  T : Seen σ A 1 t
  C : Seen σ A 1 c
  D : Seen σ A 1 u
  A0 : Seen σ A U a
  A1 : Seen σ A U f
  A2 : Seen σ A U s
  B0 : Seen σ A V b
  B1 : Seen σ A V g
  B2 : Seen σ A V r
  N : Seen σ A (U*V) n
  left : Seen σ A (U/V^2) P
  right : Seen σ A U Q

theorem Origin.descend (o : Origin σ A U V x t c u a f s b g r n P Q)
    (hs : supports A.valuation q σ)
    (m : Matrix x t c 1 u a f s b g r n P Q)
    (hb : b≠0) (hg : g≠0) (sep : P*Q=0) (nz : P≠0 ∨ Q≠0) :
    ∃ x' t' c' : peakK q, restrictResidue hs x'=x ∧ restrictResidue hs t'=t ∧
      restrictResidue hs c'=c ∧ Affine x' t' c' := by
  let φ := restrictResidue hs
  obtain ⟨x',ex⟩ := o.X.capture hs
  obtain ⟨t',et⟩ := o.T.capture hs
  obtain ⟨c',ec⟩ := o.C.capture hs
  obtain ⟨u',eu⟩ := o.D.capture hs
  obtain ⟨g',eg⟩ := o.B0.ratio o.B1 hb hs
  obtain ⟨r',er⟩ := o.B0.ratio o.B2 hb hs
  have vg : g'≠0 := by
    intro e
    rw [e,map_zero] at eg
    exact mul_ne_zero (inv_ne_zero hb) hg eg.symm
  have vn := o.B0.nonzero hb
  have N : Seen σ A U (b⁻¹*n) := ((o.B0.inv hb).mul o.N).reweight (by field_simp)
  have M := m.dilate b⁻¹ 1 (b^2*P) (by field_simp)
  rw [one_mul,one_mul,inv_mul_cancel₀ hb] at M
  refine ⟨x',t',c',ex,et,ec,?_⟩
  have fixed {d} (i : Seen σ A U d) (nd : d≠0)
      (sel : d=b^2*P ∧ Q=0 ∨ d=Q ∧ P=0) : Affine x' t' c' := by
    obtain ⟨a',ea⟩ := i.ratio o.A0 nd hs
    obtain ⟨f',ef⟩ := i.ratio o.A1 nd hs
    obtain ⟨s',es⟩ := i.ratio o.A2 nd hs
    obtain ⟨n',en⟩ := i.ratio N nd hs
    have e := M.scale_even d⁻¹
    rw [←ex,←et,←ec,←eu,←ea,←ef,←es,←eg,←er,←en] at e
    refine ⟨u',a',f',s',g',r',n',vg,?_⟩
    rcases sel with ⟨p0,z⟩|⟨q0,z⟩
    · left
      rw [←p0,inv_mul_cancel₀ nd,z,mul_zero] at e
      apply matrix_back φ
      rw [map_one,map_zero]
      exact e
    right
    rw [←q0,inv_mul_cancel₀ nd,z,mul_zero,mul_zero] at e
    apply matrix_back φ
    rw [map_one,map_zero]
    exact e
  rcases nz with p|h
  · exact fixed ((o.B0.sq.mul o.left).reweight (by field_simp))
      (mul_ne_zero (pow_ne_zero 2 hb) p) (.inl ⟨rfl,(mul_eq_zero.mp sep).resolve_left p⟩)
  exact fixed o.right h (.inr ⟨rfl,(mul_eq_zero.mp sep).resolve_right h⟩)

#print axioms matrix_back
#print axioms Origin.descend
end Return
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
