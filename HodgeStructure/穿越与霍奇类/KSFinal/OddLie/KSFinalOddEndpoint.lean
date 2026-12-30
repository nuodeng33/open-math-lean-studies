import KSFinalOddVolume

namespace KSFinal
noncomputable section
namespace OddLie


open Standard
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (F : Family ℚ I (Matrix J J ℚ)) {a b : ℕ}

variable (J₀ : Adjoint ℚ (Mat J)) (ε : ℚ)
    (hε : ε*ε=1) (hf : ∀ i, J₀.ρ (F.E i)=ε • F.E i)

def readGrade (n k : ℕ) (P : Op J) :=
  (filterValue (eigen n k) (rest n k))⁻¹ •
    filterRun ((Fintype.card J:ℚ) • shuffleMap P) (rest n k)

include hε hf in
/-- The visible skew space comes from the entire even algebra and its
    adjoint. The remaining computation uses only the tensor, trace,
    a permutation of indices and a one-variable polynomial. -/
theorem inside [Nonempty J] (q : ArrayT J ℚ b)
    (hn : Fintype.card I%4=1)
    (hg : ∀ i k, i≠k → action (F.E i*F.E k) q=0)
    (hx : ∃ x∈negative (even F) J₀, action x q≠0) :
    let S := negative (even F) J₀ ⊓ LinearMap.ker (linearAction q)
    (∃! P, traceSolution S P) ∧
    ∀ P, traceSolution S P →
      let T := readGrade (Fintype.card I) (Fintype.card I-1) P
      (even F).map T=vectors F ∧ ∀ x∈vectors F, T x=x := by
  rw [from_adjoint F J₀ ε hε hf] at hx ⊢
  refine ⟨pure_trace F q hn hg hx,?_⟩
  intro P hp
  have hn' : Fintype.card I%2=1 := by omega
  have hk : (Fintype.card I-1)%2=0 := by omega
  have he : readGrade (Fintype.card I) (Fintype.card I-1) P = cut F (Fintype.card I-1) := by
    rw [readGrade,pure_casimir F q hn hg hx P hp,cut]
  change _ ∧ _
  rw [he,← volume_grade F hn']
  exact ⟨cut_grade F hn' _ hk,cut_fixes F hn' _ hk⟩

/-- Domain restriction supplied by the even algebra and reversion. -/
def intrinsicD (U : Submodule ℚ (Mat J)) (q : Mixed I J a b) :=
  (D q).domRestrict (negative U J₀)

def decode (U : Submodule ℚ (Mat J)) (q : Mixed I J a b)
    (B : Mixed I J a b →ₗ[ℚ] Module.Dual ℚ (Mixed I J a b))
    (hb : nondeg B (intrinsicD J₀ U q)) (ht : Function.Injective (intrinsicD J₀ U q)) :
    Matrix I I ℚ →ₗ[ℚ] Mat J :=
  -((negative U J₀).subtype.comp ((readBack B (intrinsicD J₀ U q) hb ht).comp (E q)))

def rotation (d : ℚ) (i k : I) :=
  Matrix.single i k (F.ν k / d) - Matrix.single k i (F.ν i / d)

omit [Fintype I] in
theorem rotation_val (d : ℚ) (hd : d≠0) (i k : I) :
    (-(2*d)) • rotation F d i k = turn F i k := by
  rw [rotation,turn,smul_sub,smul_sub,Matrix.smul_single,Matrix.smul_single,
    Matrix.smul_single,Matrix.smul_single]
  simp only [smul_eq_mul]
  have he (x : ℚ) : -(2*d)*(x/d)= -2*x := by field_simp
  rw [he,he]

include hε hf in
/-- For E_i=L_(e_i ω) put d=ω². The result is the actual factor
    (2d)⁻¹ E_i E_k on a rotation of the original quadratic space,
    independently of which admissible pairing is used in the inversion. -/
theorem outside (q : Mixed I J a b) (hn : Fintype.card I%2=1)
    (ha : a%2=1) (hlt : a<Fintype.card I) (hg : diagonal F q) (hq : q≠0) :
    ∃ ht : Function.Injective (intrinsicD J₀ (even F) q),
    ∀ (B : Mixed I J a b →ₗ[ℚ] Module.Dual ℚ (Mixed I J a b))
      (hb : nondeg B (intrinsicD J₀ (even F) q)) (d : ℚ), d≠0 →
    ∀ i k, i≠k →
      decode J₀ (even F) q B hb ht (rotation F d i k) =
        (2*d)⁻¹ • (F.E i * F.E k) := by
  have he := from_adjoint F J₀ ε hε hf
  have ht : Function.Injective (intrinsicD J₀ (even F) q) := by
    rw [intrinsicD,he]
    exact mixed F q hn hg (odd_detect F q ha hlt hq)
  refine ⟨ht,?_⟩
  intro B hb d hd i k hi
  let x : negative (even F) J₀ :=
    ⟨F.E i*F.E k,by rw [he];exact (rotations_in F _).mp (two_le F) i k hi⟩
  have hr : E q (turn F i k) = intrinsicD J₀ (even F) q x := (hg i k hi).symm
  have hw : decode J₀ (even F) q B hb ht (turn F i k) = -(F.E i * F.E k) := by
    rw [decode,LinearMap.neg_apply,LinearMap.comp_apply,LinearMap.comp_apply,hr,readBack_eval]
    rfl
  rw [← rotation_val F d hd,map_smul,neg_smul,neg_inj] at hw
  rw [← hw,inv_smul_smul₀ (mul_ne_zero (by norm_num) hd)]

end OddLie
end
end KSFinal
