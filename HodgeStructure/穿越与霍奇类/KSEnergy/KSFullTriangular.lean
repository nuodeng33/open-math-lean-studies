import KSFullFredholm

namespace KSElliptic
open MeasureTheory Topology Filter
noncomputable section
variable {E V X P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
   [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup P] [NormedSpace ℝ P]
   [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X}

abbrev PairDeriv (P E V : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
   [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup P] [NormedSpace ℝ P] :=
   (P × E × E) →L[ℝ] V × V

def leftSlot (P E : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P]
   [NormedAddCommGroup E] [NormedSpace ℝ E] : E →L[ℝ] P × E × E :=
  (ContinuousLinearMap.inr ℝ P _).comp (ContinuousLinearMap.inl ℝ E E)

def rightSlot (P E : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P]
   [NormedAddCommGroup E] [NormedSpace ℝ E] : E →L[ℝ] P × E × E :=
  (ContinuousLinearMap.inr ℝ P _).comp (ContinuousLinearMap.inr ℝ E E)

def first (D : PairDeriv P E V) : E →L[ℝ] V :=
  (ContinuousLinearMap.fst ℝ V V).comp (D.comp (leftSlot P E))

def second (D : PairDeriv P E V) : E →L[ℝ] V :=
  (ContinuousLinearMap.snd ℝ V V).comp (D.comp (rightSlot P E))

def coupled (D : PairDeriv P E V) : (E × E) →L[ℝ] V × V :=
   D.comp (ContinuousLinearMap.inr ℝ P (E×E))

variable {R : P × E × E → V × V} {s : P} {D : PairDeriv P E V}

theorem upperZero (hD : HasStrictFDerivAt R D (s,0,0))
    (h : ∀ v, (R (s,0,v)).1 = (R (s,0,0)).1) (v : E) :
    (D (0,0,v)).1 = 0 := by
  let e := rightSlot P E
  have d : HasFDerivAt (fun y => (s,0,0) + e y) e 0 :=
    (e.hasFDerivAt).const_add _
  have w : HasFDerivAt R D ((s,0,0) + e 0) := by simpa using hD.hasFDerivAt
  have g := (w.comp (f:=fun y => (s,0,0) + e y) 0 d).fst
  have k : (fun y : E => (R ((s,0,0) + e y)).1) = (fun _ => (R (s,0,0)).1) := by
    funext y
    simpa [e,rightSlot] using h y
  change HasFDerivAt (fun y => (R ((s,0,0) + e y)).1) _ _ at g
  rw [k] at g
  have b := g.unique (hasFDerivAt_const _ _)
  exact DFunLike.congr_fun b v

theorem triangular (z : ∀ v, (D (0,0,v)).1 = 0) (u v : E) :
    coupled D (u,v) = (first D u,(D (0,u,0)).2 + second D v) := by
  change D (0,u,v) = ((D (0,u,0)).1,(D (0,u,0)).2+(D (0,0,v)).2)
  have h : ((0,u,v) : P × E × E) = (0,u,0) + (0,0,v) := by simp
  rw [h,map_add]
  exact Prod.ext (by simp [z]) rfl

theorem solveBlock (z : ∀ v, (D (0,0,v)).1 = 0)
    (a : Function.Bijective (first D)) (b : Function.Bijective (second D)) :
    Function.Bijective (coupled D) := by
  constructor
  · rintro ⟨x,y⟩ ⟨u,v⟩ hy
    rw [triangular z,triangular z,Prod.mk.injEq] at hy
    have r := a.1 hy.1
    subst u
    exact Prod.ext rfl (b.1 (add_left_cancel hy.2))
  rintro ⟨u,v⟩
  obtain ⟨x,hx⟩ := a.2 u
  obtain ⟨y,hy⟩ := b.2 (v-(D (0,x,0)).2)
  exact ⟨(x,y),by rw [triangular z,hx,hy,add_sub_cancel]⟩

variable [CompleteSpace E] [CompleteSpace V] [μ.IsOpenPosMeasure]

theorem jointInverse (hD : HasStrictFDerivAt R D (s,0,0))
    (h : ∀ v, (R (s,0,v)).1 = (R (s,0,0)).1)
    (a : LinearData μ (first D)) (b : LinearData μ (second D)) :
    (coupled D).IsInvertible :=
  bijectiveInvertible (solveBlock (upperZero hD h) a.bijective b.bijective)

theorem jointOpen [CompleteSpace P] (hD : HasStrictFDerivAt R D (s,0,0))
    (h : ∀ v, (R (s,0,v)).1 = (R (s,0,0)).1)
    (a : LinearData μ (first D)) (b : LinearData μ (second D)) (e : R (s,0,0) = 0) :
    ∃ ψ : P → E × E, ψ s = 0 ∧ Tendsto ψ (𝓝 s) (𝓝 0) ∧
       (∀ᶠ x in 𝓝 s, R (x,ψ x) = 0) ∧
       (∀ᶠ y in 𝓝 (s,0,0), R y = 0 ↔ ψ y.1 = y.2) := by
  have k := jointInverse hD h a b
  have q := hD.eventually_apply_eq_iff_implicitFunctionOfProdDomain k
  refine ⟨hD.implicitFunctionOfProdDomain k,q.self_of_nhds.mp rfl,
     hD.tendsto_implicitFunctionOfProdDomain k,?_,?_⟩
  · exact (hD.eventually_apply_implicitFunctionOfProdDomain k).mono fun _ g => g.trans e
  simpa only [e] using q

end
end KSElliptic
