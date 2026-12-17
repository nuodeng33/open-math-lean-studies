module

public import MAISO2Compression
public import MAISO2Separation

@[expose] public section

/-! Equations (1) and (2), directly for a list of unconditional advantages.
No minimax equality or sparse-witness oracle is assumed. -/
open Set
open scoped BigOperators Classical
namespace MAIS.O2.Sparse
noncomputable section
variable {I W : Type} [Fintype I] [Fintype W]

def base (v : W → ℝ) := ∑ w, max 0 (v w)
def r (v : W → ℝ) (p : W → ℝ) := ∑ w, (max 0 (v w) - p w * v w)
def cube (W : Type) := Icc (0 : W → ℝ) 1
def best (v : W → ℝ) (w : W) : ℝ := if 0 ≤ v w then 1 else 0

omit [Fintype W] in
theorem best_mem (v : W → ℝ) : best v ∈ cube W := by
  constructor <;> intro w <;> simp [best] <;> split <;> norm_num

theorem base_best (v : W → ℝ) : (∑ w, best v w * v w) = base v := by
  refine Finset.sum_congr rfl fun w _ => ?_
  unfold best
  split
  · rename_i h; rw [one_mul,max_eq_right h]
  · rename_i h; rw [zero_mul,max_eq_left (le_of_not_ge h)]

theorem base_upper (v : W → ℝ) {p : W → ℝ} (hp : p ∈ cube W) :
    (∑ w, p w * v w) ≤ base v := by
  apply Finset.sum_le_sum
  intro w _
  have hl : 0 ≤ p w := hp.1 w
  have hu : p w ≤ 1 := hp.2 w
  rcases le_total 0 (v w) with h|h
  · exact (mul_le_of_le_one_left h hu).trans (le_max_right _ _)
  · exact (mul_nonpos_of_nonneg_of_nonpos hl h).trans (le_max_left _ _)

def avg (d : I → W → ℝ) (a : I → ℝ) := fun w => ∑ i, a i * d i w
def dual (d : I → W → ℝ) (a : I → ℝ) := (∑ i, a i * base (d i)) - base (avg d a)
def levels (d : I → W → ℝ) (S : Finset I) :=
  {t : ℝ | ∃ p ∈ cube W, ∀ i ∈ S, r (d i) p ≤ t}
def J (d : I → W → ℝ) (S : Finset I) := sInf (levels d S)

theorem r_eq (v p : W → ℝ) : r v p = base v - ∑ w, p w * v w := by
  simp only [r,base,Finset.sum_sub_distrib]

theorem mix_r (d : I → W → ℝ) (a : I → ℝ) (p : W → ℝ) :
    (∑ i, a i * r (d i) p) = (∑ i, a i * base (d i)) - ∑ w, p w * avg d a w := by
  simp_rw [r_eq, mul_sub,Finset.mul_sum]
  rw [Finset.sum_sub_distrib,Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ)
    (f:=fun i w => a i * (p w * d i w))]
  simp only [avg,Finset.mul_sum,mul_left_comm (p _) (a _)]

theorem weak {d : I → W → ℝ} {a : I → ℝ} (ha : a ∈ stdSimplex ℝ I)
    {S : Finset I} (hS : supp a ⊆ S) {t : ℝ} (ht : t ∈ levels d S) : dual d a ≤ t := by
  obtain ⟨p,hp,h⟩ := ht
  calc
    _ ≤ (∑ i, a i * r (d i) p) := by
      rw [mix_r,dual]
      exact sub_le_sub_left (base_upper (avg d a) hp) _
    _ ≤ ∑ i, a i * t := by
      apply Finset.sum_le_sum
      intro i _
      rcases eq_or_lt_of_le (ha.1 i) with he|he
      · rw [← he,zero_mul,zero_mul]
      · exact mul_le_mul_of_nonneg_left (h i (hS (mem_supp.mpr he))) he.le
    _ = t := by rw [← Finset.sum_mul,ha.2,one_mul]

theorem r_affine (v p q : W → ℝ) {a b : ℝ} (hab : a+b=1) :
    r v (a • p + b • q) = a*r v p + b*r v q := by
  unfold r
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro w _
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  linear_combination -(max 0 (v w))*hab

theorem strong (d : I → W → ℝ) (t : ℝ) (h : ∀ a ∈ stdSimplex ℝ I, dual d a ≤ t) :
    t ∈ levels d Finset.univ := by
  let R := fun (p : W → ℝ) i => r (d i) p - t
  let T := R '' cube W
  have hn : T.Nonempty := ⟨_,best 0,best_mem _,rfl⟩
  have hk : IsCompact T :=
    (isCompact_Icc : IsCompact (cube W)).image (show Continuous R by unfold R r; fun_prop)
  have hc : Convex ℝ T := by
    rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ a b ha hb hab
    refine ⟨a • p + b • q,(convex_Icc 0 1 : Convex ℝ (cube W)) hp hq ha hb hab,?_⟩
    ext i
    simp only [R,r_affine _ _ _ hab,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    linear_combination t*hab
  by_contra hbad
  have hd : Disjoint (Iic (0:I → ℝ)) T := by
    rw [Set.disjoint_left]
    rintro _ hh ⟨p,hp,rfl⟩
    exact hbad ⟨p,hp,fun i _ => sub_nonpos.mp (hh i)⟩
  obtain ⟨a,ha,hsep⟩ := alternative hn hc hk hd
  let p := best (avg d a)
  have he := hsep (R p) ⟨p,best_mem _,rfl⟩
  simp only [R,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,ha.2,one_mul] at he
  unfold p at he
  rw [mix_r,base_best] at he
  exact (h a ha).not_gt (sub_pos.mp he)

theorem duality [Nonempty I] (d : I → W → ℝ) :
    ∃ a ∈ stdSimplex ℝ I, IsGreatest (dual d '' stdSimplex ℝ I) (dual d a) ∧
      IsLeast (levels d Finset.univ) (dual d a) ∧ J d Finset.univ = dual d a := by
  obtain ⟨i⟩ : Nonempty I := inferInstance
  have hc : Continuous (dual d) := by unfold dual base avg; fun_prop
  obtain ⟨a,ha,hmax⟩ := (isCompact_stdSimplex ℝ I).exists_isMaxOn
    ⟨_,single_mem_stdSimplex ℝ i⟩ hc.continuousOn
  have hleast : IsLeast (levels d Finset.univ) (dual d a) :=
    ⟨strong d _ (fun _ hb => hmax hb),fun _ ht => weak ha (Finset.subset_univ _) ht⟩
  refine ⟨a,ha,⟨⟨a,ha,rfl⟩,?_⟩,hleast,hleast.csInf_eq⟩
  rintro _ ⟨b,hb,rfl⟩
  exact hmax hb

#print axioms duality

end
end MAIS.O2.Sparse
