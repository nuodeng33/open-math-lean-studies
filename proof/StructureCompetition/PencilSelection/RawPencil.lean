module

public import StructureCompetition.PencilSelection.OldRetraction

/-!
# Normalization of a guarded raw weak pair

PAIR-OBSTRUCTION.md §5. Both leading scalars are arbitrary
nonzero reals, with a single input translation for the two
factors and the terminal old readout. The pair tests are taken
in the monic centered normalization.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

def trialShift (f : ℝ[X]) := centerShift (monicAt 24 f)
def trialFirst (f : ℝ[X]) := taylor (trialShift f) (monicAt 24 f)
def trialSecond (f g : ℝ[X]) := taylor (trialShift f) (monicAt 20 (eraseHead f g))

def trialRetraction (f g : ℝ[X]) : ℝ[X] →ₗ[ℝ] ℝ[X] :=
  (taylor (-(trialShift f))).comp
    ((prefixRetraction (trialFirst f) (trialSecond f g)).comp (taylor (trialShift f)))

def trialProduct (f g : ℝ[X]) := f*eraseHead f g

structure RawPencil where
  P : Prefix
  F : ℝ[X]
  G : ℝ[X]
  standard : StandardPair F G
  first : F ∈ P.V*P.V
  second : G ∈ P.V*P.V
  guards : PairGuards F G
  a : ℝ
  b : ℝ
  t : ℝ
  ha : a ≠ 0
  hb : b ≠ 0

def RawPencil.f (Q : RawPencil) := C Q.a*taylor Q.t Q.F
def RawPencil.g (Q : RawPencil) := C Q.b*taylor Q.t Q.G
abbrev RawPencil.old (Q : RawPencil) := Q.P.V.map (taylor Q.t)

variable {p : ℝ[X]} {n : ℕ} {c : ℝ}

theorem recover_monic (hm : p.Monic) (hd : p.natDegree = n) (hc : c ≠ 0) (t : ℝ) :
    (C c*taylor t p).coeff n = c ∧ monicAt n (C c*taylor t p) = taylor t p := by
  have ht : (taylor t p).coeff n = 1 := hd ▸ (coeff_taylor_natDegree t p).trans hm
  have he : (C c*taylor t p).coeff n = c := by rw [coeff_C_mul,ht,mul_one]
  exact ⟨he,by rw [monicAt,he,← mul_assoc,← map_mul,inv_mul_cancel₀ hc,map_one,one_mul]⟩

variable (Q : RawPencil)

theorem RawPencil.degree_first : Q.f.natDegree = 24 := by
  rw [f,natDegree_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr Q.ha),natDegree_taylor,Q.standard.deg1]

theorem RawPencil.degree_second : Q.g.natDegree = 20 := by
  rw [g,natDegree_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr Q.hb),natDegree_taylor,Q.standard.deg2]

theorem RawPencil.erase : eraseHead Q.f Q.g = Q.g := by
  rw [eraseHead,coeff_eq_zero_of_natDegree_lt (Q.degree_second.trans_lt (by decide : 20 < 24)),
    map_zero,zero_mul,sub_zero]

theorem RawPencil.pivots : Q.f.coeff 24 ≠ 0 ∧ (eraseHead Q.f Q.g).coeff 20 ≠ 0 := by
  rw [Q.erase]
  exact ⟨(recover_monic Q.standard.first Q.standard.deg1 Q.ha Q.t).1.trans_ne Q.ha,
    (recover_monic Q.standard.second Q.standard.deg2 Q.hb Q.t).1.trans_ne Q.hb⟩

theorem RawPencil.shift : trialShift Q.f = -Q.t := by
  rw [trialShift,f,(recover_monic Q.standard.first Q.standard.deg1 Q.ha Q.t).2,
    centerShift,translated_row Q.standard.deg1.le]
  have hc : Nat.choose 24 23 = 24 := Nat.choose_succ_self_right 23
  rw [show 24-23+1 = 2 from rfl,Finset.sum_range_succ,Finset.sum_range_succ,
    Finset.sum_range_zero,Nat.zero_add,Nat.choose_self,show 1+23 = 24 from rfl,hc,
    Q.standard.topF,square_centered Q.first]
  push_cast
  ring

theorem RawPencil.normalized : trialFirst Q.f = Q.F ∧ trialSecond Q.f Q.g = Q.G := by
  rw [trialFirst,trialSecond,Q.shift,Q.erase,f,g,
    (recover_monic Q.standard.first Q.standard.deg1 Q.ha Q.t).2,
    (recover_monic Q.standard.second Q.standard.deg2 Q.hb Q.t).2,taylor_taylor,taylor_taylor,
    neg_add_cancel,taylor_zero,taylor_zero]
  exact ⟨rfl,rfl⟩

theorem RawPencil.readout {z : ℝ[X]} (hz : z ∈ Q.old) : trialRetraction Q.f Q.g z = z := by
  obtain ⟨v,hv,rfl⟩ := Submodule.mem_map.mp hz
  rw [trialRetraction,LinearMap.comp_apply,LinearMap.comp_apply,Q.shift,Q.normalized.1,
    Q.normalized.2,taylor_taylor,neg_add_cancel,taylor_zero,neg_neg,
    prefixRetraction_weak Q.standard Q.first Q.second hv]

end
end StructureCompetition.PencilSelection
