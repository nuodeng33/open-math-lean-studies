import Ch4.TrueCharts

/-! Chapter 4 §4.2. A final 24+8 product is allowed an arbitrary common
five-product prefix. Exhaust the prefix before taking any closures. -/
namespace MultiplicationBudget.JointDensity
open Set Metric Polynomial ABCCommon
noncomputable section

def Other (Y : Space ℝ) : Prop :=
  ∃ A W, Grow 3 A ∧ Via A 8 8 W ∧ Via W 16 8 Y

def Twelves (Y : Space ℝ) : Prop :=
  ∃ A W, Grow 3 A ∧ Via A 8 4 W ∧ Via W 12 12 Y

theorem fifth_options {P D : ℝ[X]} {Y : Space ℝ} (run : Grow 5 Y)
    (hp : P ∈ Y) (hd : D ∈ Y) (ep : P.natDegree = 24) (ed : D.natDegree = 8) :
    Twelves Y ∨ Other Y := by
  cases run with
  | @step _ W x y four hx hy =>
    have hw : Cap W 16 := four.cap
    have hxy := full_deg hw hp (by omega)
    have hdeg := deg_product (f:=x) (g:=y) (by omega)
    have hdx := hw _ hx
    have hdy := hw _ hy
    have hD := cut hw (by omega) hd (by omega)
    cases four with
    | @step _ V f g three hf hg =>
      have hv : Cap V 8 := three.cap
      have hfg : 8 < (f*g).natDegree := by
        by_cases h : 8 < x.natDegree
        · rw [full_deg hv hx h]; exact h
        rw [full_deg hv hy (by omega)]; omega
      have hD' := cut hv hfg hD (by omega)
      obtain ⟨b,H,t⟩ := three_tower three hD' (by omega)
      have h₁ : x.natDegree ≤ 8 ∨ x.natDegree = (f*g).natDegree :=
        (old_or_deg hv hfg hx).imp_left (hv _)
      have h₂ : y.natDegree ≤ 8 ∨ y.natDegree = (f*g).natDegree :=
        (old_or_deg hv hfg hy).imp_left (hv _)
      by_cases he : (f*g).natDegree = 12
      · exact Or.inl ⟨V,_,three,t.twelve hf hg he,via hx hy (by omega) (by omega)
          (by decide) (by decide)⟩
      exact Or.inr ⟨V,_,three,t.sixteen hf hg (by omega),
        via_order hx hy (by omega) (by decide) (by decide)⟩

def otherPair (P D : ℝ[X]) := ∃ Y, Other Y ∧ P ∈ Y ∧ D ∈ Y

theorem unrestricted_pair {P D : ℝ[X]} (ep : P.natDegree = 24) (ed : D.natDegree = 8) :
    Pair P D ↔ Pair12 P D ∨ otherPair P D := by
  constructor
  · rintro ⟨Y,run,hp,hd⟩
    rcases fifth_options run hp hd ep ed with ⟨A,W,h₃,h₄,h₅⟩ | h
    · obtain ⟨x,hx,y,hy,_,_,ex,ey,rfl⟩ := h₅
      exact Or.inl ⟨_,h₄.grow h₃,x,hx,y,hy,ex,ey,hp,hd⟩
    exact Or.inr ⟨_,h,hp,hd⟩
  rintro (h | ⟨_,⟨_,_,h₃,h₄,h₅⟩,hp,hd⟩)
  · exact (h.twentyFour ed).pair
  exact ⟨_,h₅.grow (h₄.grow h₃),hp,hd⟩

def Unrestricted (Q : ℝ[X]) := Q.natDegree = 32 ∧
  ∃ Y Z, Grow 5 Y ∧ Via Y 24 8 Z ∧ Q ∈ Z

def Alternative (Q : ℝ[X]) := Q.natDegree = 32 ∧
  ∃ Y Z, Other Y ∧ Via Y 24 8 Z ∧ Q ∈ Z

theorem unrestricted_iff (Q : ℝ[X]) :
    Unrestricted Q ↔ BCScalar.Path .C Q ∨ Alternative Q := by
  constructor
  · rintro ⟨hq,Y,Z,h₅,h₆,hm⟩
    have hcases : Twelves Y ∨ Other Y := by
      obtain ⟨P,hp,D,hd,_,_,ep,ed,_⟩ := h₆
      exact fifth_options h₅ hp hd ep ed
    rcases hcases with ⟨A,W,h₃,h₄,h⟩ | h
    · exact Or.inl ⟨hq,A,W,Y,Z,⟨h₃,h₄,h⟩,h₆,hm⟩
    exact Or.inr ⟨hq,Y,Z,h,h₆,hm⟩
  rintro (⟨hq,_,_,Y,Z,stage,h₆,hm⟩|⟨hq,Y,Z,⟨_,_,h₃,h₄,h₅⟩,h₆,hm⟩)
  · exact ⟨hq,Y,Z,stage.five.grow (stage.four.grow stage.run),h₆,hm⟩
  exact ⟨hq,Y,Z,h₅.grow (h₄.grow h₃),h₆,hm⟩

def all24 : Set BCScalar.Coefficients := {x | ∃ Q, Unrestricted Q ∧ x = BCScalar.coeffs Q}
def via16 : Set BCScalar.Coefficients := {x | ∃ Q, Alternative Q ∧ x = BCScalar.coeffs Q}

theorem via16_nonempty : via16.Nonempty := by
  let A := addRow E ((X : ℝ[X])^8)
  let W := addRow A ((X : ℝ[X])^16)
  let Y := addRow W ((X : ℝ[X])^24)
  let Z := addRow Y ((X : ℝ[X])^32)
  have h₃ : Grow 3 A := by
    unfold A
    rw [show (X:ℝ[X])^8=X^4*X^4 by ring]
    exact grow_E.step x4E x4E
  have h₄ : Via A 8 8 W :=
    ⟨X^8,newRow _ _,X^8,newRow _ _,monic_X_pow _,monic_X_pow _,natDegree_X_pow _,
      natDegree_X_pow _,by rw [← pow_add]⟩
  have h₅ : Via W 16 8 Y :=
    ⟨X^16,newRow _ _,X^8,h₄.le (newRow _ _),monic_X_pow _,monic_X_pow _,natDegree_X_pow _,
      natDegree_X_pow _,by rw [← pow_add]⟩
  have h₆ : Via Y 24 8 Z :=
    ⟨X^24,newRow _ _,X^8,h₅.le (h₄.le (newRow _ _)),monic_X_pow _,monic_X_pow _,natDegree_X_pow _,
      natDegree_X_pow _,by rw [← pow_add]⟩
  exact ⟨_,X^32,⟨natDegree_X_pow _,Y,Z,⟨A,W,h₃,h₄,h₅⟩,h₆,newRow _ _⟩,rfl⟩

theorem all24_eq : all24 = BCScalar.outputs .C ∪ via16 := by
  ext x
  simp only [all24,via16,BCScalar.outputs,mem_ofPred_eq,mem_union,unrestricted_iff,or_and_right,
    exists_or]

theorem full_24_distance (y : BCScalar.Coefficients) :
    infDist y (closure all24) = min (BCWire.value .C y) (infDist y (closure via16)) := by
  rw [all24_eq,closure_union,← BCWire.raw_closure,
    finite_union_distance (BCWire.nonempty_image .C).closure via16_nonempty.closure,
    infDist_closure,BCWire.raw_distance]

#print axioms Other
#print axioms Twelves
#print axioms fifth_options
#print axioms otherPair
#print axioms unrestricted_pair
#print axioms Unrestricted
#print axioms Alternative
#print axioms unrestricted_iff
#print axioms all24
#print axioms via16
#print axioms via16_nonempty
#print axioms all24_eq
#print axioms full_24_distance
end
end MultiplicationBudget.JointDensity
