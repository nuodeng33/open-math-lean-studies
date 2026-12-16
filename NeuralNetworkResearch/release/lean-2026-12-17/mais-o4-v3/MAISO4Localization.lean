import MAISO4Low

/-! # Localization of the full sublevel as q ↓ 0, uniformly over caps -/
open scoped BigOperators Classical Topology
open Filter Set MeasureTheory
namespace MAIS.O4.Endpoint
noncomputable section
open O4FirstCap Rank SparseUniform

abbrev Domain := ℝ × Params 2 3

def frame (p : Domain) : W3 := Matrix.of p.2.1

def ZeroLimit (W : W3) (b : X3) :=
    b=0 ∧ (∀ i, G W i i = 1) ∧ Cluster W

def limits (q : ℝ) (W : W3) (b : X3) : Prop :=
    (∀ i, (G W i i-1)^2+(b i)^2 ≤ 512*q) ∧
    (∀ i j, i ≠ j → H (G W i j) (b i) ≤ 2*q) ∧
    (1-q)*doubleCost W b ≤ 1/3

theorem limit_zero {W : W3} {b : X3} (hl : limits 0 W b) : ZeroLimit W b := by
  obtain ⟨ht,hh,hd⟩ := hl
  have hz : b = 0 := by
    funext i
    change b i = 0
    apply sq_eq_zero_iff.mp
    nlinarith only [ht i,sq_nonneg (G W i i-1),sq_nonneg (b i)]
  have he (i : Fin 3) : G W i i = 1 := by
    apply sub_eq_zero.mp
    apply sq_eq_zero_iff.mp
    nlinarith only [ht i,sq_nonneg (G W i i-1),sq_nonneg (b i)]
  subst b
  refine ⟨rfl,he,G_face he ?_ ?_⟩
  · intro i j hij
    exact H_zero (le_antisymm (by simpa using hh i j hij) (H_nonneg ..))
  · simp only [doubleCost,pairCost,Pi.zero_apply,he,G_symm W 1 0,G_symm W 2 0,
      G_symm W 2 1] at hd
    linarith only [hd]

theorem closed_limits : IsClosed {p : Domain | limits p.1 (frame p) p.2.2} := by
  simp only [limits,setOf_and,setOf_forall]
  apply IsClosed.inter
  · apply isClosed_iInter; intro i
    apply isClosed_le _ (by fun_prop)
    simp only [G,frame,Matrix.mul_apply,Matrix.of_apply,Matrix.transpose_apply]
    fun_prop
  apply IsClosed.inter
  · apply isClosed_iInter; intro i
    apply isClosed_iInter; intro j
    apply isClosed_iInter; intro _
    apply isClosed_le _ (by fun_prop)
    simp only [G,frame,Matrix.mul_apply,Matrix.of_apply,Matrix.transpose_apply]
    fun_prop
  · apply isClosed_le _ continuous_const
    simp only [doubleCost,pairCost,G,frame,Matrix.mul_apply,Matrix.of_apply,Matrix.transpose_apply]
    fun_prop

/-- No normalized coordinate chart is assumed: all actual weights and biases
of every sublevel competitor lie near the balanced antipodal limit. -/
theorem localize (good : Set Domain) (ho : IsOpen good)
    (hg : ∀ W b, ZeroLimit W b → (0,W,b) ∈ good) :
    ∀ᶠ q in 𝓝[>] (0:ℝ), ∀ W b, Low q W b → (q,W,b) ∈ good := by
  let box' : Set (Params 2 3) := Icc (fun _ _ => (-2:ℝ),fun _ => (-1:ℝ))
    (fun _ _ => (2:ℝ),fun _ => (1:ℝ))
  let B := ((Icc (0:ℝ) 1 ×ˢ box') ∩ {p : Domain | limits p.1 (frame p) p.2.2}) ∩ goodᶜ
  have hb : IsCompact B :=
    (((isCompact_Icc.prod isCompact_Icc).inter_right closed_limits).inter_right ho.isClosed_compl)
  have hn : 0 ∉ Prod.fst '' B := by
    rintro ⟨⟨t,W,b⟩,⟨⟨_,ht⟩,hc⟩,he⟩
    change t=0 at he
    subst t
    exact hc (hg (Matrix.of W) b (limit_zero ht))
  have hn' := (hb.image continuous_fst).isClosed.isOpen_compl.mem_nhds hn
  filter_upwards [mem_nhdsWithin_of_mem_nhds hn'] with q hq
  intro W b h
  by_contra hh
  apply hq
  exact ⟨(q,W,b),⟨⟨⟨⟨h.pos.le,by linarith [h.tiny]⟩,h.box⟩,
    ⟨h.tight,fun i j ij => (h.one i j ij).2,h.two⟩⟩,hh⟩,rfl⟩
#print axioms localize

end
end MAIS.O4.Endpoint
