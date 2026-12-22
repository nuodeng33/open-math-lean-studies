module

public import StructureCompetition.PencilSelection.ChartCase

/-!
# A direct twenty can be replaced by a second twelve-by-twelve product

PAIR-OBSTRUCTION.md §5. Perturb the octic operand toward the
twelve and rescale it. The resulting two high products give the
same upper mark and a nearby lower factor with degree at most
twenty. No old readout needs to be approximated separately.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

variable {P : Prefix} {F G u v p q D : ℝ[X]} {s e : ℝ}

theorem monicTwelve_difference (hp : p ∈ P.V) (hq : q ∈ P.V)
    (hm : monicTwelve p) (hn : monicTwelve q) : (p-q).natDegree ≤ 8 := by
  rcases leading_steps (P.V.sub_mem hp hq) with h|h
  · exact h
  have he : (p-q).coeff 12 = 0 := by
    have ht : p.coeff 12 = 1 := hm.2 ▸ hm.1.coeff_natDegree
    have hu : q.coeff 12 = 1 := hn.2 ▸ hn.1.coeff_natDegree
    rw [coeff_sub,ht,hu,sub_self]
  have hz : p-q ≠ 0 := by intro hz; rw [hz,natDegree_zero] at h; omega
  exact (leadingCoeff_ne_zero.mpr hz (by rw [← coeff_natDegree,h,he])).elim

theorem lift_drop (hp : p ∈ P.V) (hq : q ∈ P.V) (hu : u ∈ P.V)
    (hm : monicTwelve p) (hn : monicTwelve q) (ht : monicTwelve u) :
    (u*P.T-p*q).natDegree ≤ 20 := by
  have h₁ := monicTwelve_difference hu hp ht hm
  have h₂ := monicTwelve_difference (T_mem P) hq ⟨monic_T _,degree_T _⟩ hn
  rw [show u*P.T-p*q = (u-p)*P.T + p*(P.T-q) by ring]
  exact (natDegree_add_le ..).trans (max_le
    (natDegree_mul_le.trans (Nat.add_le_add h₁ (degree_T P).le))
    (natDegree_mul_le.trans (Nat.add_le_add hm.2.le h₂)))

def liftFirst (F D : ℝ[X]) (s e : ℝ) := F-C s*(C e*D)
def liftSecond (G D : ℝ[X]) (e : ℝ) := G+C e*D

theorem lift_position (F G D : ℝ[X]) (s e b : ℝ)
    (hk : (liftSecond G D e).coeff 20 ≠ 0) :
    liftFirst F D s e + C ((s+b)*(liftSecond G D e).coeff 20) *
      monicAt 20 (liftSecond G D e) =
      F+C s*G+C b*(liftSecond G D e) := by
  rw [map_mul (f := C) (s+b),monicAt,mul_assoc,← mul_assoc
    (C ((liftSecond G D e).coeff 20)),← map_mul,mul_inv_cancel₀ hk,map_one,one_mul,
    map_add,liftFirst,liftSecond]
  ring

theorem lifted_marks (hp : p ∈ P.V) (hq : q ∈ P.V) (hm : monicTwelve p)
    (hn : monicTwelve q) (hr : F+C s*G-p*q ∈ P.V)
    (hu : u ∈ P.V) (hv : v ∈ P.V) (ht : monicTwelve u) (hd : v.natDegree = 8)
    (hg : G-u*v ∈ P.V) (hD : D = u*P.T-p*q) (he : e ≠ 0)
    (hk : (liftSecond G D e).coeff 20 ≠ 0) :
    separated P (liftFirst F D s e) (monicAt 20 (liftSecond G D e)) 0 := by
  let k := (liftSecond G D e).coeff 20
  have hne : (s+0)*k ≠ (s+e⁻¹)*k := by
    intro h
    have hz := add_left_cancel (mul_right_cancel₀ hk h)
    exact inv_ne_zero he hz.symm
  refine ⟨_,_,hne,abs_pos.mpr (sub_ne_zero.mpr hne),⟨p,hp,q,hq,hm,hn,?_⟩,?_⟩
  · rw [lift_position _ _ _ _ _ _ hk,map_zero,zero_mul,add_zero]
    exact hr
  have hsmall : C e⁻¹*v ∈ P.U := by
    rcases high_augment (bounded_U P) (show 8 < P.T.natDegree by rw [degree_T];decide)
        hv with h|h
    · exact mul_C_mem _ h
    rw [degree_T] at h
    omega
  obtain ⟨hw,h₁⟩ := twelve_input P hsmall
  refine ⟨u,hu,_,hw,ht,h₁,?_⟩
  rw [lift_position _ _ _ _ _ _ hk,liftSecond,mul_add (C e⁻¹),← mul_assoc (C e⁻¹),
    ← map_mul,inv_mul_cancel₀ he,map_one,one_mul,hD]
  convert P.V.add_mem hr (mul_C_mem e⁻¹ hg) using 1
  ring

end
end StructureCompetition.PencilSelection
