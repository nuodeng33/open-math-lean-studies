module

public import LogRank.ShrinkCovariance

/-! A soft threshold for one covariance, with an exact change of
witness. The threshold may be used even at singular input maps. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Parcel

open Matrix Angle Compression
variable {I : Type} [Fintype I]

private theorem damp_exists (H : Matrix I I ℝ) (hh : H.PosSemidef)
    (τ : ℝ) (ht : 0 < τ) :
    ∃ R : Matrix I I ℝ, Rᵀ = R ∧ short R ∧
      (Rᵀ * H * R).trace ≤ (Fintype.card I : ℝ) * τ ∧
      ∀ u : I → ℝ, R *ᵥ (u + τ⁻¹ • (H *ᵥ u)) = u := by
  classical
  obtain ⟨A,ha,he⟩ := root_exists hh
  obtain ⟨P,hp⟩ := shrink_exists A ht
  let R := (1 : Matrix I I ℝ) - P
  have hr : Rᵀ = R := by rw [show R = _ - P from rfl,transpose_sub,transpose_one,hp.symmetric]
  have hd (u : I → ℝ) : R *ᵥ u = u - P *ᵥ u := by
    rw [show R = _ - P from rfl,sub_mulVec,one_mulVec]
  refine ⟨R,hr,?_,?_,?_⟩
  · intro u
    rw [hd]
    exact hp.drop u
  · have hm := hp.compare 1
    rw [Matrix.one_mul,sub_self] at hm
    have hzero : mass (0 : Matrix I I ℝ) = 0 := by simp [mass]
    rw [hzero,zero_add,show mass (1 : Matrix I I ℝ) = (Fintype.card I : ℝ) by
      rw [mass,transpose_one,Matrix.one_mul,trace_one],mul_comm τ] at hm
    have hv : A - P*A = R*A := by
      rw [show R = _ - P from rfl,Matrix.sub_mul,Matrix.one_mul]
    rw [hv,mass,transpose_mul,sym ha,hr,← Matrix.mul_assoc,Matrix.mul_assoc R A,he] at hm
    rw [hr]
    exact hm
  · have heq : H * R = τ • P := by
      apply Matrix.mulVec_injective
      funext u
      rw [← mulVec_mulVec,hd,← he,← mulVec_mulVec,smul_mulVec]
      simpa only [sym ha] using hp.normal u
    have heq' : R * H = τ • P := by
      have h := congrArg Matrix.transpose heq
      rwa [transpose_mul,hr,sym hh,transpose_smul,hp.symmetric] at h
    intro u
    rw [mulVec_add,mulVec_smul,mulVec_mulVec,heq',smul_mulVec,
      inv_smul_smul₀ ht.ne',hd,sub_add_cancel]

theorem step_exists {X : Type} [Fintype X] (G : X → Matrix I I ℝ)
    (hg : ∀ i, (G i).PosSemidef) (τ : ℝ) (ht : 0 < τ) :
    ∃ step : Matrix I I ℝ → X → Matrix I I ℝ, ∀ D : Matrix I I ℝ,
      ∃ Q : X → Matrix I I ℝ,
        (∀ x, Angle.short (Q x)) ∧
        (∀ x, Angle.short D → Angle.short (step D x)) ∧
        (∀ x i, ((step D x)ᵀ * G i * step D x).trace = (Q x * (Dᵀ * G i * D)).trace) ∧
        (∀ x, ((step D x)ᵀ * G x * step D x).trace ≤ (Fintype.card I : ℝ) * τ) ∧
        (∀ x (u : I → ℝ), (step D x) *ᵥ
          (u + τ⁻¹ • (Dᵀ *ᵥ (G x *ᵥ (D *ᵥ u)))) = D *ᵥ u) := by
  classical
  have h (D : Matrix I I ℝ) (x : X) : (Dᵀ * G x * D).PosSemidef := by
    simpa only [transpose_transpose] using sandwich (hg x) Dᵀ
  choose R hr hs hb hw using fun D x => damp_exists _ (h D x) τ ht
  refine ⟨fun D x => D * R D x, fun D => ⟨fun x => R D x * (R D x)ᵀ,?_,?_,?_,?_,?_⟩⟩
  · intro x u
    simp only [hr,← mulVec_mulVec]
    exact (hs D x _).trans (hs D x u)
  · intro x hd u
    rw [← mulVec_mulVec]
    exact (hd _).trans (hs D x u)
  · intro x i
    simp only [transpose_mul,← Matrix.mul_assoc]
    rw [trace_mul_comm _ (R D x)]
    simp only [Matrix.mul_assoc]
  · intro x
    rw [transpose_mul]
    simpa only [Matrix.mul_assoc] using hb D x
  · intro x u
    rw [← mulVec_mulVec]
    congr 1
    simpa only [← mulVec_mulVec] using hw D x u

end LogRank.Parcel
