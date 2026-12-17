module

public import MAISO2SparseWitnesses

@[expose] public section

/-! Real witnesses need not themselves be rational queries. Approximate
within the same face, preserving every strict lower bound on J. -/
open Set Filter
open scoped BigOperators Classical Topology
namespace MAIS.O2.Sparse
noncomputable section
variable {I W P : Type} [Fintype I] [Fintype W] [Fintype P]

def Rational (p : P → ℝ) : Prop := ∀ i, ∃ r : ℚ, (r:ℝ) = p i

def raw (q x : P → ℝ) (i : P) := if 0 < q i then max 0 (x i) else 0

theorem rational_face {q : P → ℝ} (hq : q ∈ stdSimplex ℝ P)
    {U : Set (P → ℝ)} (hu : U ∈ 𝓝 q) :
    ∃ p ∈ stdSimplex ℝ P, Rational p ∧ supp p ⊆ supp q ∧ p ∈ U := by
  let Z := fun x => ∑ i, raw q x i
  let F := fun x i => raw q x i / Z x
  have he (i : P) : raw q q i = q i := by
    unfold raw
    split
    · exact max_eq_right (hq.1 i)
    · exact (le_antisymm (hq.1 i) (le_of_not_gt ‹_›))
  have hZ : Z q = 1 := by simp only [Z,he,hq.2]
  have hF : F q = q := by ext; simp [F,hZ,he]
  have hr (i : P) : Continuous (fun x => raw q x i) := by
    by_cases h : 0 < q i
    · simp only [raw,if_pos h]; fun_prop
    · simp only [raw,if_neg h]; fun_prop
  have hc : Continuous Z := continuous_finsetSum _ fun i _ => hr i
  have hf : ContinuousAt F q := continuousAt_pi.mpr fun i =>
    (hr i).continuousAt.div hc.continuousAt (by simp [hZ])
  have hU : {x | F x ∈ U} ∈ 𝓝 q := hf (by rwa [hF])
  have hV : {x | 0 < Z x} ∈ 𝓝 q := hc.continuousAt (lt_mem_nhds (by rw [hZ]; norm_num))
  have hd : DenseRange (fun v : P → ℚ => fun i => (v i:ℝ)) :=
    DenseRange.piMap (X:=fun _ : P => ℚ) (Y:=fun _ => ℝ) (f:=fun _ => Rat.cast)
      (fun _ => Rat.denseRange_cast)
  obtain ⟨_,⟨hp,hx⟩,z,rfl⟩ := mem_closure_iff_nhds.mp (hd q) _ (inter_mem hU hV)
  let x := fun i => (z i:ℝ)
  change 0 < Z x at hx
  have hrat (i : P) : ∃ v : ℚ, (v:ℝ) = raw q x i := by
    by_cases h : 0 < q i
    · rcases le_total 0 (x i) with hi|hi
      · exact ⟨z i,by rw [raw,if_pos h,max_eq_right hi]⟩
      · exact ⟨0,by rw [raw,if_pos h,max_eq_left hi,Rat.cast_zero]⟩
    · exact ⟨0,by rw [raw,if_neg h,Rat.cast_zero]⟩
  choose y hy using hrat
  refine ⟨F x,⟨?_,?_⟩,?_,?_,hp⟩
  · intro i
    apply div_nonneg _ hx.le
    unfold raw
    split <;> simp
  · unfold F
    rw [← Finset.sum_div]
    exact div_self hx.ne'
  · intro i
    refine ⟨y i/(∑ j,y j),?_⟩
    simp [F,Z,Rat.cast_sum,hy]
  · intro i hi
    rw [mem_supp] at hi ⊢
    by_contra hn
    simp [F,raw,hn] at hi

theorem rational_above [Nonempty I] (D : I → P → W → ℝ)
    {q : P → ℝ} (hq : q ∈ stdSimplex ℝ P) {t : ℝ} (ht : t < J (mix D q) Finset.univ) :
    ∃ p ∈ stdSimplex ℝ P, Rational p ∧ supp p ⊆ supp q ∧ t < J (mix D p) Finset.univ := by
  obtain ⟨a,ha,_,_,he⟩ := duality (mix D q)
  rw [he] at ht
  have hf : Continuous (fun p => dual (mix D p) a) := by unfold dual mix avg base; fun_prop
  obtain ⟨p,hp,hr,hs,ht'⟩ := rational_face hq
    (show {p | t < dual (mix D p) a} ∈ 𝓝 q from hf.continuousAt (lt_mem_nhds ht))
  obtain ⟨b,hb,hmax,_,he'⟩ := duality (mix D p)
  refine ⟨p,hp,hr,hs,?_⟩
  rw [he']
  exact lt_of_lt_of_le ht' (hmax.2 ⟨a,ha,rfl⟩)

#print axioms rational_above

abbrev tasks (P : Type) [Fintype P] := {p : P → ℝ // p ∈ stdSimplex ℝ P ∧ Rational p}

def Common (D : I → P → W → ℝ) (δ : ℝ) : Prop :=
  ∃ π : tasks P → W → ℝ, ∀ t, π t ∈ cube W ∧ ∀ i, r (mix D t.val i) (π t) ≤ δ

def rationalValues (D : I → P → W → ℝ) : Set ℝ :=
  {v | ∃ p ∈ stdSimplex ℝ P, Rational p ∧ (supp p).card ≤ Fintype.card W + 1 ∧
    J (mix D p) Finset.univ = v}

theorem rational_lub [Nonempty I] [Nonempty P] (D : I → P → W → ℝ) :
    ∃ q ∈ stdSimplex ℝ P, (supp q).card ≤ Fintype.card W + 1 ∧
      IsMaxOn (fun p => J (mix D p) Finset.univ) (stdSimplex ℝ P) q ∧
      IsLUB (rationalValues D) (J (mix D q) Finset.univ) := by
  obtain ⟨q,hq,hk,hmax,_⟩ := theorem1 D
  refine ⟨q,hq,hk,hmax,?_,?_⟩
  · rintro _ ⟨p,hp,_,_,rfl⟩
    exact hmax hp
  · intro u hu
    by_contra! h
    obtain ⟨p,hp,hr,hs,ht⟩ := rational_above D hq h
    exact ht.not_ge (hu ⟨p,hp,hr,(Finset.card_le_card hs).trans hk,rfl⟩)

theorem common_iff [Nonempty I] [Nonempty P] (D : I → P → W → ℝ) (δ : ℝ) :
    Common D δ ↔ ∀ q ∈ stdSimplex ℝ P, J (mix D q) Finset.univ ≤ δ := by
  constructor
  · rintro ⟨π,hπ⟩ q hq
    by_contra! h
    obtain ⟨p,hp,hr,_,ht⟩ := rational_above D hq h
    obtain ⟨a,_,_,hmin,he⟩ := duality (mix D p)
    rw [he] at ht
    let t : tasks P := ⟨p,hp,hr⟩
    exact ht.not_ge (hmin.2 ⟨π t,(hπ t).1,fun i _ => (hπ t).2 i⟩)
  · intro h
    have ha (t : tasks P) : ∃ p ∈ cube W, ∀ i, r (mix D t.val i) p ≤ δ := by
      obtain ⟨a,_,_,hmin,he⟩ := duality (mix D t.val)
      obtain ⟨p,hp,hu⟩ := hmin.1
      refine ⟨p,hp,fun i => (hu i (Finset.mem_univ _)).trans ?_⟩
      rw [← he]
      exact h t.val t.property.1
    choose π hπ using ha
    exact ⟨π,hπ⟩

#print axioms rational_lub
#print axioms common_iff

end
end MAIS.O2.Sparse
