module

public import MAISDecayOrbit

@[expose] public section

/-! Identify the two residual characters in the permutation modules.
These are true complex irreducibles certified by splitting and exact
inner products, not formal names for proposed classes. -/
namespace MAIS.CosetSelection
open MAIS.Decay CategoryTheory
noncomputable section

def pointChar := (permFD (Fin 5)).character
def pairChar := (permFD TwoSet).character
def standard : S5 → ℂ := pointChar - 1
def pairResidual : S5 → ℂ := pairChar - pointChar

theorem point_apply (s : S5) : pointChar s = (nPoint s : ℂ) := by
  simp [pointChar,permFD_char,nPoint]
theorem pair_apply (s : S5) : pairChar s = (nPair s : ℂ) := by
  simp [pairChar,permFD_char,nPair]

private theorem orbit_pairing {u v : S5 → ℤ} {φ ψ : S5 → ℂ} (hφ : ∀ s, φ s = (u s : ℂ))
    (hψ : ∀ s, ψ s⁻¹ = (v s : ℂ)) {n : ℤ} (h : ∑ s ∈ permutations, u s*v s = n) :
    charPair φ ψ = (120:ℂ)⁻¹ * n := by
  rw [permutations_eq_univ] at h
  unfold charPair
  rw [order_s5,← h,Int.cast_sum]
  simp only [hφ,hψ,Int.cast_mul,Nat.cast_ofNat]

theorem fixed_pairs :
    charPair pointChar 1 = 1 ∧ charPair pairChar 1 = 1 ∧
    charPair pointChar pointChar = 2 ∧ charPair pairChar pointChar = 2 ∧
    charPair pairChar pairChar = 3 := by
  obtain ⟨_,hp,hq,hpp,hqp,hqq⟩ := orbit_certificates
  have h1 (s : S5) : (1 : S5 → ℂ) s⁻¹ = ((1:ℤ) : ℂ) := by simp
  have hp' (s : S5) : pointChar s⁻¹ = (nPoint s : ℂ) := by
    simp [pointChar,permFD_char,nPoint,fixedX_inv]
  have hq' (s : S5) : pairChar s⁻¹ = (nPair s : ℂ) := by
    simp [pairChar,permFD_char,nPair,fixedX_inv]
  rw [orbit_pairing (v:=fun _ => 1) point_apply h1 (n:=120) (by simpa using hp),
      orbit_pairing (v:=fun _ => 1) pair_apply h1 (n:=120) (by simpa using hq),
      orbit_pairing point_apply hp' hpp,orbit_pairing pair_apply hp' hqp,orbit_pairing pair_apply hq' hqq]
  norm_num

theorem pairing_symm (φ ψ : S5 → ℂ) : charPair φ ψ = charPair ψ φ := by
  unfold charPair
  congr 1
  apply Fintype.sum_equiv (Equiv.inv S5)
  intro s
  simp [mul_comm]

theorem pairing_left (φ ψ μ : S5 → ℂ) :
    charPair (φ-ψ) μ = charPair φ μ - charPair ψ μ := by
  simp only [charPair,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib,mul_sub]

theorem pairing_right (φ ψ μ : S5 → ℂ) :
    charPair μ (φ-ψ) = charPair μ φ - charPair μ ψ := by
  simp only [charPair,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]

theorem trivial_char : (1 : S5 → ℂ) ∈ irreducibles S5 := by
  let ρ : Representation ℂ S5 ℂ := 1
  have hc : (FDRep.of ρ).character = 1 := by
    funext a
    change LinearMap.trace ℂ ℂ (1 : Module.End ℂ ℂ) = (1:ℂ)
    simp [LinearMap.trace_one]
  refine ⟨FDRep.of ρ,norm_one_simple _ ?_,hc⟩
  rw [hc]
  simp [charPair,order_s5]

private theorem away_trivial (X : Type) [MulAction S5 X] [Fintype X] [DecidableEq X]
    (h : charPair (permFD X).character 1 = 1) :
    ∃ Z : FDRep ℂ S5, Z.character = (permFD X).character - 1 := by
  obtain ⟨U,hU,hu⟩ := trivial_char
  obtain ⟨Z,hZ⟩ := peel (permFD X) U (by rw [hu,h]; exact one_ne_zero)
  exact ⟨Z,by rwa [hu] at hZ⟩

theorem residual_irreducible :
    standard ∈ irreducibles S5 ∧ pairResidual ∈ irreducibles S5 := by
  obtain ⟨hp,hq,hpp,hqp,hqq⟩ := fixed_pairs
  obtain ⟨P,hP⟩ := away_trivial (Fin 5) hp
  obtain ⟨Q,hQ⟩ := away_trivial TwoSet hq
  change P.character = pointChar - 1 at hP
  change Q.character = pairChar - 1 at hQ
  have ht : charPair (1 : S5 → ℂ) 1 = 1 := by simp [charPair,order_s5]
  haveI hS : Simple P := norm_one_simple P (by
    rw [hP,pairing_left,pairing_right,pairing_right,pairing_symm 1 pointChar,hp,hpp,ht]
    norm_num)
  obtain ⟨V,hV⟩ := peel Q P (by
    rw [hP,hQ,pairing_left,pairing_right,pairing_right,pairing_symm 1 pointChar,hp,hq,hqp,ht]
    norm_num)
  rw [hQ,hP,sub_sub_sub_cancel_right] at hV
  refine ⟨⟨P,hS,hP⟩,V,norm_one_simple V ?_,hV⟩
  rw [hV,pairing_left,pairing_right,pairing_right,pairing_symm pointChar pairChar,hqp,hqq,hpp]
  norm_num

#print axioms residual_irreducible
end
end MAIS.CosetSelection
