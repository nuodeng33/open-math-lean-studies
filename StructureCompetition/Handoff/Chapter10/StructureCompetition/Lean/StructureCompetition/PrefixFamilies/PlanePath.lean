module

public import StructureCompetition.PrefixFamilies.Plane
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Tactic.LinearCombination

/-! PREFIX-CONTACT §7. Direct approximation along a polynomial path of genuine programs. -/
@[expose] public section
namespace StructureCompetition.PrefixFamilies
open Polynomial PencilSelection
open scoped Polynomial
noncomputable section

variable {Θ : Set Parameters} {v w o : Parameters} {P Q W Y : ℝ[X]} {a : ℝ}

def along (P U : ℝ[X]) (t : ℝ) := C (1-t)*P + C t*U
def straight (x y : ℝ) : ℝ[X] := C x*(1-X)+C y*X
def track (W P Q : ℝ[X]) := W^2 + W - (P^2 + Q)

theorem along_row (P U : ℝ[X]) (t : ℝ) (i : ℕ) :
    (along P U t).coeff i = (1-t)*P.coeff i+t*U.coeff i := by
  rw [along,coeff_add,coeff_C_mul,coeff_C_mul]

theorem along_low {U : ℝ[X]} (p : P.natDegree ≤ 6) (u : U.natDegree ≤ 6) (t : ℝ) :
    (along P U t).natDegree ≤ 6 :=
  (natDegree_add_le ..).trans (max_le ((natDegree_C_mul_le ..).trans p)
    ((natDegree_C_mul_le ..).trans u))

theorem track_degree (h : W.Monic) (d : W.natDegree = 12)
    (p : P.natDegree ≤ 6) (q : Q.natDegree ≤ 6) :
    (track W P Q).Monic ∧ (track W P Q).natDegree = 24 := by
  have top : (W^2).natDegree = 24 := by rw [natDegree_pow,d]
  have lo : (W-(P^2+Q)).natDegree < (W^2).natDegree := by
    apply (natDegree_sub_le ..).trans_lt
    exact max_lt (by omega) ((natDegree_add_le ..).trans_lt
      (max_lt (by rw [natDegree_pow];omega) (by omega)))
  rw [track,add_sub_assoc]
  exact ⟨(h.pow 2).add_of_left (degree_lt_degree lo),
    (natDegree_add_eq_left_of_natDegree_lt lo).trans top⟩

theorem track_run (h : W.Monic) (d : W.natDegree = 12)
    (inc : ∀ x y, planePoint o v w x y ∈ Θ)
    (p : P.natDegree ≤ 6) (q : Q.natDegree ≤ 6) (hz : P.coeff 0 = 0)
    (nz : minor v w P Q ≠ 0) : attainable Θ 2 (track W P Q) := by
  obtain ⟨θ,mem,hp,hq⟩ := solve_plane inc p q nz
  obtain ⟨mon,degree⟩ := track_degree h d p q
  apply Exists.intro θ
  refine ⟨mem,(elimination θ (by omega) mon).mpr ?_⟩
  have lo : (C (1/2:ℝ)).natDegree < W.natDegree := by rw [d];simp
  have dm := (natDegree_add_eq_left_of_natDegree_lt lo).trans d
  refine ⟨W+C (1/2),P,h.add_of_left (degree_lt_degree lo),by omega,dm.le,by omega,hp,hz,?_⟩
  have id : track W P Q - ((W + C (1/2))^2 - P^2) = -Q - C ((1/2:ℝ)^2) := by
    have two : C (1/2:ℝ) + C (1/2:ℝ) = 1 := by rw [←map_add,show (1/2:ℝ)+1/2=1 by norm_num,map_one]
    rw [track,map_pow]
    linear_combination -W*two
  rw [id]
  exact (space θ).sub_mem ((space θ).neg_mem hq) (small_mem θ (by simp))

def lineTest (v w : Parameters) (P Q U V : ℝ[X]) :=
  straight (dot v P) (dot v U)*straight (dot w Q) (dot w V) -
    straight (dot w P) (dot w U)*straight (dot v Q) (dot v V)

theorem line_eval (v w : Parameters) (P Q U V : ℝ[X]) (t : ℝ) :
    eval t (lineTest v w P Q U V) = minor v w (along P U t) (along Q V t) := by
  have step (z : Parameters) (A B : ℝ[X]) :
      eval t (straight (dot z A) (dot z B)) = dot z (along A B t) := by
    simp only [straight,eval_add,eval_sub,eval_mul,eval_X,eval_C,eval_one,dot,along_row]
    ring
  rw [lineTest,eval_sub,eval_mul,eval_mul,step,step,step,step,minor]

theorem path_closure {n : ℕ} (f : ℝ → VectorAt n) (c : Continuous f) (p : ℝ[X])
    (nz : eval 1 p ≠ 0) {S : Set (VectorAt n)} (pick : ∀ t, eval t p ≠ 0 → f t ∈ S) :
    f 0 ∈ closure S := by
  by_contra miss
  have z : (0:ℝ) ∈ f ⁻¹' (closure S)ᶜ := miss
  obtain ⟨δ,hδ,h⟩ := Metric.isOpen_iff.mp (isClosed_closure.isOpen_compl.preimage c) 0 z
  have pn : p ≠ 0 := fun eq => nz (by rw [eq,eval_zero])
  apply Set.Ioo_infinite hδ
  refine p.roots.toFinset.finite_toSet.subset ?_
  intro t ht
  have hball : t ∈ Metric.ball (0:ℝ) δ := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos ht.1]
    exact ht.2
  apply Multiset.mem_toFinset.mpr
  rw [mem_roots pn,IsRoot]
  exact Classical.byContradiction fun nonzero => h hball (subset_closure (pick _ nonzero))

end
end StructureCompetition.PrefixFamilies
