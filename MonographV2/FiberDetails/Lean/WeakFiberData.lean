import WeakFiberSmooth
import StructureCompetition.PencilSelection.RestoredData

namespace StructureCompetition.PencilSelection.WeakFiber
open Polynomial Module Filter Topology
open scoped ContDiff Polynomial
noncomputable section

open Submodule

theorem old_mem (x : Input) : residue x ∈ (head x).V := by
  let P := head x
  have hh := U_le_V P (H_mem P)
  have hi := early_le_V P
  exact P.V.add_mem (P.V.add_mem (mul_C_mem _ (T_mem P))
    (P.V.add_mem (mul_C_mem _ hh)
      (P.V.add_mem (P.V.add_mem (mul_C_mem _ (hi early_X4)) (mul_C_mem _ (hi early_X2)))
        (mul_C_mem _ (hi early_X))))) (constant_in (hi early_one) _)

theorem high_mem (x : Input) (hh : (head x).h ≠ 0) :
    high x ∈ (head x).V * (head x).V := by
  let P := head x
  let U := P.V * P.V
  have h := U_le_V P (H_mem P)
  have t := T_mem P
  exact U.add_mem (U.add_mem (U.add_mem (U.add_mem (mul_mem_mul t t)
    (mul_C_mem _ (mul_mem_mul t h))) (mul_C_mem _ (mul_mem_mul h h)))
    (square_six_mul P hh (short_bound _))) (square_six P (short_bound _))

theorem low_mem (x : Input) (hh : (head x).h ≠ 0) :
    low x ∈ (head x).V * (head x).V := by
  let P := head x
  let U := P.V * P.V
  have h := U_le_V P (H_mem P)
  unfold low
  dsimp only
  rw [add_mul]
  exact U.add_mem (U.add_mem (mul_mem_mul (P.V.add_mem (T_mem P) (mul_C_mem _ h)) h)
    (square_six_mul P hh (short_bound _))) (square_six P (short_bound _))

def Top (n : ℕ) (p : ℝ[X]) := p.Monic ∧ p.natDegree = n ∧ p.coeff (n-1) = 0

variable {p q : ℝ[X]} {m n : ℕ}
theorem Top.product (hp : Top m p) (hq : Top n q) (hm : 0 < m) (hn : 0 < n) :
    Top (m+n) (p*q) := by
  refine ⟨hp.1.mul hq.1,?_,?_⟩
  · rw [hp.1.natDegree_mul hq.1,hp.2.1,hq.2.1]
  rw [second_row hp.2.1.le hq.2.1.le hm hn,hp.2.2,hq.2.2,mul_zero,zero_mul,add_zero]

theorem Top.extend (hp : Top n p) (hq : q.natDegree < n-1) : Top n (p+q) := by
  have h : q.natDegree < p.natDegree := by rw [hp.2.1]; omega
  refine ⟨hp.1.add_of_left (degree_lt_degree h),
    (natDegree_add_eq_left_of_natDegree_lt h).trans hp.2.1,?_⟩
  rw [coeff_add,hp.2.2,coeff_eq_zero_of_natDegree_lt hq,add_zero]

theorem top_H (P : Prefix) : Top 8 P.H := by
  refine ⟨monic_H P,degree_H P,?_⟩
  simp only [Prefix.H,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X]
  norm_num

theorem top_T (P : Prefix) : Top 12 P.T := by
  have hl : Top 4 P.L := by
    refine ⟨monic_L P,degree_L P,?_⟩
    simp only [Prefix.L,quartic,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X]
    norm_num
  exact (top_H P).product hl (by decide) (by decide)

theorem top_high (x : Input) : Top 24 (high x) := by
  let P := head x
  have h : Top 24 (P.T*P.T) := (top_T P).product (top_T P) (by decide) (by decide)
  unfold high
  dsimp only
  refine (((h.extend ?_).extend ?_).extend ?_).extend ?_
  · apply lt_of_le_of_lt (natDegree_C_mul_le _ _)
    exact natDegree_mul_le.trans_lt (by rw [degree_T,degree_H]; decide)
  · apply lt_of_le_of_lt (natDegree_C_mul_le _ _)
    exact natDegree_mul_le.trans_lt (by rw [degree_H]; decide)
  · exact natDegree_mul_le.trans_lt ((Nat.add_le_add (short_bound _) (degree_H _).le).trans_lt (by decide))
  · exact (short_bound _).trans_lt (by decide)

theorem top_low (x : Input) : Top 20 (low x) := by
  let P := head x
  have t : Top 12 (P.T+C x.2.2.1.1*P.H+short x.2.2.1.2.1) :=
    ((top_T P).extend ((natDegree_C_mul_le _ _).trans_lt (by rw [degree_H]; decide))).extend
      ((short_bound _).trans_lt (by decide))
  exact (t.product (top_H P) (by decide) (by decide)).extend ((short_bound _).trans_lt (by decide))

theorem top_result (x : Input) : Top 44 (result x) :=
  ((top_high x).product (top_low x) (by decide) (by decide)).extend
    ((bounded_V _ _ (old_mem x)).trans_lt (by decide))

theorem Top.scale {r : ℝ} (hr : r ≠ 0) (hp : Top n p) : Top n (dilate r n p) := by
  have hd := (dilate_degree hr n p).trans hp.2.1
  refine ⟨monic_of_natDegree_le_of_coeff_eq_one _ hd.le ?_,hd,?_⟩
  · rw [dilate_coeff hr le_rfl,tsub_self,pow_zero,one_mul,← hp.2.1,hp.1.coeff_natDegree]
  rw [dilate_coeff hr (by omega),hp.2.2,mul_zero]

theorem square_scale {r : ℝ} (hr : r ≠ 0) (P : Prefix) (hn : 12 ≤ n)
    (hp : p ∈ P.V*P.V) :
    dilate r n p ∈ (scaledPrefix r P).V * (scaledPrefix r P).V := by
  let U := (scaledPrefix r P).V * (scaledPrefix r P).V
  refine Submodule.mul_induction_on hp ?_ ?_
  · intro f hf g hg
    have e : dilate r (n+12) (f*g) ∈ U := by
      rw [dilate_mul]
      exact mul_mem_mul (scaled_V hr P hn f hf) (scaled_V hr P le_rfl g hg)
    apply remove_scalar_mem (pow_ne_zero 12 hr)
    rw [dilate,← mul_assoc,← map_mul, mul_comm (r^12),← pow_add]
    exact e
  intro f g hf hg
  rw [dilate_add]
  exact U.add_mem hf hg

def prefixAt (r : ℝ) (x : Input) := scaledPrefix r (head x)
def firstAt (r : ℝ) (x : Input) := dilate r 24 (high x)
def secondAt (r : ℝ) (x : Input) := dilate r 20 (low x)
def oldAt (r : ℝ) (x : Input) := dilate r 44 (residue x)

def Realization (Y : ℝ[X]) (r : ℝ) (x : Input) : Prop :=
  let P := prefixAt r x
  let F := firstAt r x
  let G := secondAt r x
  let w := oldAt r x
  Program initial 4 P.V ∧ P.h ≠ 0 ∧ StandardPair F G ∧
  F ∈ P.V * P.V ∧ G ∈ P.V * P.V ∧ w ∈ P.V ∧ Y = F*G + w

theorem value_output {r : ℝ} (hr : r ≠ 0) (x : Input) :
    output r x = lowTarget (dilate r 44 (result x)) := by
  funext i
  rw [output,weight_apply,lowTarget,dilate_coeff hr (show i.val ≤ 44 by omega)]

theorem value_factors (r : ℝ) (x : Input) :
    dilate r 44 (result x) = firstAt r x * secondAt r x + oldAt r x := by
  rw [result,dilate_add,show 44=24+20 from rfl,dilate_mul]; rfl

theorem realization_iff {Y : ℝ[X]} (hy : centered44 Y) {r : ℝ} (hr : r ≠ 0)
    {x : Input} (hx : (head x).h ≠ 0) :
    Realization Y r x ↔ output r x = lowTarget Y := by
  rw [value_output hr]
  constructor
  · intro h
    rw [value_factors,h.2.2.2.2.2.2]
  intro e
  have hf := (top_high x).scale hr
  have hg := (top_low x).scale hr
  refine ⟨program_V _,?_,⟨hf.1,hf.2.1,hg.1,hg.2.1⟩,
    square_scale hr _ (by decide : 12 ≤ 24) (high_mem x hx),
    square_scale hr _ (by decide : 12 ≤ 20) (low_mem x hx),
    scaled_V hr _ (by decide : 12 ≤ 44) _ (old_mem x),?_⟩
  · rw [prefixAt,scaled_residue]
    exact mul_ne_zero (pow_ne_zero _ hr) hx
  · rw [← value_factors]
    exact (centered44.ext ((top_result x).scale hr) hy e).symm

theorem valid_near {x : Input} (h : (head x).h ≠ 0) :
    ∀ᶠ y in 𝓝 x, (head y).h ≠ 0 := by
  have c : Continuous (fun y => (head y).h) := by
    simp only [head,Prefix.h,Prefix.u,Prefix.v]
    fun_prop
  exact c.continuousAt.eventually (isOpen_ne.mem_nhds h)

end
end StructureCompetition.PencilSelection.WeakFiber
