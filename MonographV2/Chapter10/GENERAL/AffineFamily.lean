import PairScalarCover
namespace MF01.General
open MvPolynomial Set
noncomputable section
variable {P₀ : Type*} [NormedAddCommGroup P₀] [NormedSpace ℝ P₀]

structure AffineFamily (P₀ : Type*) where
  A : P₀ → ℝ
  B : P₀ → ℝ
  Cc : P₀ → ℝ
  L : P₀ → Matrix (Fin 3) (Fin 3) ℝ
  v : P₀ → R3

def AffineFamily.Smooth (F : AffineFamily P₀) : Prop :=
  ContDiff ℝ 1 F.A ∧ ContDiff ℝ 1 F.B ∧ ContDiff ℝ 1 F.Cc ∧
  (∀ i j, ContDiff ℝ 1 (fun p => F.L p i j)) ∧
  (∀ i, ContDiff ℝ 1 (fun p => F.v p i))

def AffineFamily.value (F : AffineFamily P₀) (w:P₀ × R3) : R3 :=
  evalVec (affineQuadrics (F.A w.1) (F.B w.1) (F.Cc w.1) (F.L w.1) (F.v w.1)) w.2

def AffineFamily.detPoly (F : AffineFamily P₀) (p:P₀) : Q :=
  (affineJac (F.A p) (F.B p) (F.Cc p) (F.L p) (F.v p)).det

def AffineFamily.stratum (F : AffineFamily P₀) (j : Fin 3) (w:P₀ × R3) : ℝ :=
  eval w.2 (![F.detPoly w.1,pderiv 0 (F.detPoly w.1),pderiv 1 (pderiv 0 (F.detPoly w.1))] j)

theorem family_value_smooth {F:AffineFamily P₀} (h:F.Smooth) : ContDiff ℝ 1 F.value := by
  rcases h with ⟨hA,hB,hC,hL,hv⟩
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [AffineFamily.value,evalVec,affineQuadrics,quadrics] <;> fun_prop

set_option maxHeartbeats 1200000 in
theorem family_stratum_smooth {F:AffineFamily P₀} (h:F.Smooth) (j:Fin 3) :
    ContDiff ℝ 1 (F.stratum j) := by
  rcases h with ⟨hA,hB,hC,hL,hv⟩
  unfold AffineFamily.stratum AffineFamily.detPoly
  fin_cases j <;>
    simp [affineJac_eq,affineRows,jacRows,Matrix.det_fin_three,pderiv_X] <;>
    fun_prop

omit [NormedAddCommGroup P₀] [NormedSpace ℝ P₀] in
theorem family_regular {F:AffineFamily P₀} (p:P₀) (u:R3)
    (h : eval u (F.detPoly p) ≠ 0) :
    (fderiv ℝ (fun u => F.value (p,u)) u).IsInvertible :=
  affine_regular (F.A p) (F.B p) (F.Cc p) (F.L p) (F.v p) u h

omit [NormedAddCommGroup P₀] [NormedSpace ℝ P₀] in
theorem family_singular_stratum {F:AffineFamily P₀} (p:P₀) (u:R3)
    (h : eval u (F.detPoly p)=0) :
    ∃ j, (p,u) ∈ scalarReg (F.stratum j) j := by
  obtain h0 | h1 | h2 := singular_three_strata (F.A p) (F.B p) (F.Cc p) (F.L p) (F.v p) u h
  · exact ⟨0,h0⟩
  · exact ⟨1,h1⟩
  · exact ⟨2,h2⟩

variable [FiniteDimensional ℝ P₀]

def bothSingular (F1 F2:AffineFamily P₀) : Set (P₀ × R3 × R3) :=
  {w | eval w.2.1 (F1.detPoly w.1)=0 ∧ eval w.2.2 (F2.detPoly w.1)=0}

theorem both_singular_cover {F1 F2:AffineFamily P₀} (h1:F1.Smooth) (h2:F2.Smooth) :
    HasThinCover (P₀ × R2 × R2) (bothSingular F1 F2) := by
  apply hasThinCover_mono (hasThinCover_iUnion (I := Fin 3 × Fin 3)
      (Z := fun jk => scalarPair (F1.stratum jk.1) (F2.stratum jk.2) jk.1 jk.2) ?_)
  · rintro ⟨p,u,v⟩ ⟨hu,hv⟩
    obtain ⟨j,hj⟩ := family_singular_stratum p u hu
    obtain ⟨k,hk⟩ := family_singular_stratum p v hv
    exact mem_iUnion.mpr ⟨(j,k),hj,hk⟩
  · rintro ⟨j,k⟩
    exact scalar_pair_cover (family_stratum_smooth h1 j) (family_stratum_smooth h2 k) j k

#print axioms both_singular_cover
#print axioms family_stratum_smooth
end
end MF01.General
