module

public import PairBReal.Pair

/-! PAIR-CHARTS. The reciprocal criterion lifts to two ordinary five-product readouts with all old coordinates fixed. -/
@[expose] public section
namespace MultiplicationBudget.PairBReal
open Filter Topology Set ABCCommon Polynomial PairB PairPrefix
noncomputable section

variable {p : Base} {u v : Four} {y : Data}
  {f g G D : ℝ[X]} {a b c d e h j k : ℝ}

def primary (y : Data) (v : Auxiliary) := completed y + writeAux y.1 v
def secondary (p : Base) (a : ℝ) (g : ℝ[X]) := T p + (C a*H p + g)
def output (y : Data) (v : Auxiliary) (a : ℝ) (g : ℝ[X]) : Ordinary :=
  (vec 20 (primary y v),vec 12 (secondary y.1 a g))

lemma primary_head (y : Data) (v : Auxiliary) : Head 20 (primary y v) := by
  rw [primary,completed,add_assoc]
  have ht : Head 20 (core y.1) := (T_head _).mul (H_head _) (by decide) (by decide)
  exact ht.add (by have := (realized_range y.1 y.2 v).1;omega)

lemma old_U (p : Base) (a : ℝ) (hg : g ∈ E) : C a*H p + g ∈ U p :=
  (U p).add_mem (cMul a (H_mem p)) (E_le_U p hg)

lemma secondary_head (p : Base) (a : ℝ) (hg : g ∈ E) : Head 12 (secondary p a g) := by
  exact (T_head p).add (by have := cap_U p _ (old_U p a hg);omega)

lemma output_fits (y : Data) (v : Auxiliary) (a : ℝ) (hg : g ∈ E) :
    Fits y (primary y v) (secondary y.1 a g) := by
  rw [Fits,primary,secondary,add_sub_cancel_left,add_sub_cancel_left]
  exact ⟨old_mem _ _,old_U _ _ hg⟩

lemma output_mem (hy : y ∈ realized) (v : Auxiliary) (a : ℝ) (hg : g ∈ E) :
    output y v a g ∈ joint 20 12 Pair :=
  ⟨_,_,(output_fits y v a hg).real hy,(primary_head y v).degree.le,
    (secondary_head _ a hg).degree.le,rfl⟩

lemma cont_core {α : Type*} [TopologicalSpace α] {z : α → Base} (h : Continuous z) :
    ContRows (fun i => core (z i)) := (cont_T h).mul (cont_H h)

lemma cont_primary (v : Auxiliary) : ContRows (fun y => primary y v) := by
  simp only [primary,completed,add_assoc]
  exact (cont_core continuous_fst).add (cont_write continuous_fst continuous_snd continuous_const)

lemma cont_output (v : Auxiliary) (a : ℝ) (g : ℝ[X]) : Continuous (fun y => output y v a g) :=
  ((cont_primary v).vec 20).prodMk (((cont_T continuous_fst).add
    (((cont_fixed (C a)).mul (cont_H continuous_fst)).add (cont_fixed g))).vec 12)

lemma rendered_limit (hy : criterion y) (v : Auxiliary) (a : ℝ) (hg : g ∈ E) :
    output y v a g ∈ closure (joint 20 12 Pair) := by
  have hs : (fun y => output y v a g) '' realized ⊆ joint 20 12 Pair := by
    rintro _ ⟨z,hz,rfl⟩
    exact output_mem hz v a hg
  exact closure_mono hs (image_closure_subset_closure_image (cont_output v a g)
    (mem_image_of_mem _ ((criterion_iff y).mpr hy)))

theorem Fits.sufficient (h : Fits y G D) (hy : criterion y) :
    (vec 20 G,vec 12 D) ∈ closure (joint 20 12 Pair) := by
  obtain ⟨v,he⟩ := aux_exists h.1
  obtain ⟨g,hg,a,ha⟩ := splitRow h.2
  have hh := rendered_limit hy v a hg
  have hm : C a*H y.1+g = D-T y.1 := by rw [ha,smul_eq_C_mul,add_comm]
  rwa [output,primary,secondary,he,hm,add_sub_cancel,add_sub_cancel] at hh

end
end MultiplicationBudget.PairBReal
