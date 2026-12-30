import GraftBook

namespace EdgeAssembly
open Metric StructureCompetition SharedLift Finset
open scoped RealInnerProductSpace
noncomputable section
universe u v
variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T : Type*} [Fintype T]
variable {I : Type*} [Fintype I] [DecidableEq I] [Nontrivial I]
variable {C : Type v} [Fintype C] {P : Type*}
variable {s : I → ℝ} {a b : C → I}

open JointSlope

def realizes (s : I → ℝ) (a b : C → I)
    (L : P → E →ₗ[ℝ] ℝ) (y : I → E) (q : C → E) :=
  ∀ p e, bond s (fun i => L p (y i)) (a e) (b e) = L p (q e)

def solves (s : I → ℝ) (a b : C → I) (y : I → E) (x : E) :=
  ∃ w : I → ℝ, (∀ i, 0 < w i) ∧ (∑ i, w i = 1) ∧
    stable (arc a b) (fun i => w i * s i) ∧ (∑ i, w i • y i) = x

omit [DecidableEq I] [Nontrivial I] in
theorem check {w : I → ℝ} (L : P → E →ₗ[ℝ] ℝ)
    (sep : ∀ x y, (∀ p, L p x = L p y) → x = y)
    (y : I → E) (x : E) :
    (∀ p, (∑ i, w i * L p (y i)) = L p x) ↔ (∑ i, w i • y i) = x := by
  constructor
  · intro h
    apply sep
    intro p
    simp only [map_sum,map_smul,smul_eq_mul]
    exact h p
  · intro h p
    simpa only [map_sum,map_smul,smul_eq_mul] using congrArg (L p) h

omit [DecidableEq I] in
theorem edgeCriterion (L : P → E →ₗ[ℝ] ℝ)
    (sep : ∀ x y, (∀ p, L p x = L p y) → x = y)
    {y : I → E} {q : C → E} (hr : realizes s a b L y q) (x : E)
    (hp : bipolar (arc a b) s) (hc : connects (arc a b)) :
    solves s a b y x ↔ inside q x := by
  have hd : twoLayers (arc a b) :=
    fun _ _ _ h g => ((hp.2 _ _ h).2).not_ge (hp.2 _ _ g).1.le
  have hj := joint (s:=s) hd (fun p i => L p (y i)) (fun p => L p x)
  unfold realizes at hr
  simp_rw [hr,check L sep,hp,hc,true_and] at hj
  exact hj

theorem rationalize {q : C → E} {x : E} (h : inside q x)
    (L : P → E →ₗ[ℝ] ℝ) (sep : ∀ x y, (∀ p, L p x = L p y) → x = y)
    (M : C → P → ℚ) (v : P → ℚ) (hm : ∀ i p, L p (q i) = (M i p:ℝ))
    (hv : ∀ p, L p x = (v p:ℝ)) :
    ∃ w : C → ℚ, (∀ i, 0 < w i) ∧ (∑ i, w i = 1) ∧ (∑ i, (w i:ℝ) • q i) = x := by
  obtain ⟨r,hr,hs,he⟩ := h
  have h0 := (check (w:=r) L sep q x).mpr he
  simp_rw [hm,hv] at h0
  obtain ⟨w,hw,h1,h⟩ := descendWeights univ M v r (fun i _ => (hr i).le) hs h0
  refine ⟨w,fun i => (hw i (mem_univ _)).2.mpr (hr i),h1,(check L sep q x).mp ?_⟩
  intro p
  simp only [hm,hv,←h p,Rat.cast_sum,Rat.cast_mul]

end
end EdgeAssembly
