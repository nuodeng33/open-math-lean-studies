module
public import Ch6Upper.Plane56Chart

@[expose] public section

/-! Ordered multiplication histories. A recorded pivot is the degree of
    an actual new readout absent from the whole previous linear space. -/
namespace Ch6Upper.Plane56.Word
open Polynomial MultiplicationBudget
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000

abbrev Step := ℕ × ℕ × ℕ

def gates : List Step :=
  [(1,1,2),(2,2,4),(4,1,5),(5,5,10),(10,4,14),(14,14,28),(14,14,24),(28,28,56)]

inductive Trace : Space ℝ → List Step → ℝ[X] → Prop where
  | finish {V : Space ℝ} {p : ℝ[X]} (hp : p ∈ V) : Trace V [] p
  | gate {V : Space ℝ} {p f g r : ℝ[X]} {a b d : ℕ} {l : List Step}
      (hf : f ∈ V) (hg : g ∈ V) (df : f.natDegree = a) (dg : g.natDegree = b)
      (hr : r ∈ V ⊔ Submodule.span ℝ {f*g}) (dr : r.natDegree = d)
      (fresh : ∀ q ∈ V, q.natDegree ≠ d)
      (rest : Trace (V ⊔ Submodule.span ℝ {f*g}) l p) :
      Trace V ((a,b,d) :: l) p

theorem Trace.computes {V : Space ℝ} {l : List Step} {p : ℝ[X]} (h : Trace V l p) :
    Computes V l.length p := by
  induction h with
  | finish hp => exact .finish hp
  | gate hf hg _ _ _ _ _ _ ih => exact .gate hf hg ih

def Covered (V : Space ℝ) (s : Finset ℕ) := ∀ p ∈ V, p.natDegree ∈ s

theorem initial : Covered (inputs ℝ) {0,1} := by
  intro p hp
  have bound : p.natDegree ≤ 1 := by
    change p ∈ Submodule.span ℝ ({1,X} : Set ℝ[X]) at hp
    induction hp using Submodule.span_induction with
    | mem p hp =>
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hp
      rcases hp with rfl|rfl <;> simp
    | zero => simp
    | add x y _ _ hx hy => exact natDegree_add_le_of_degree_le hx hy
    | smul a x _ hx => exact (natDegree_smul_le a x).trans hx
  simp only [Finset.mem_insert,Finset.mem_singleton]
  omega

theorem grow {V : Space ℝ} {s : Finset ℕ} {p r : ℝ[X]} {d : ℕ} (h : Covered V s)
    (hd : d ∉ s) (hr : r ∈ V ⊔ Submodule.span ℝ {p}) (dr : r.natDegree = d) :
    Covered (V ⊔ Submodule.span ℝ {p}) (insert d s) := by
  have incl : V ⊔ Submodule.span ℝ {p} ≤ V ⊔ Submodule.span ℝ {r} := by
    refine sup_le le_sup_left (Submodule.span_le.mpr ?_)
    intro y hy
    rw [show y = p from hy]
    change p ∈ V ⊔ Submodule.span ℝ {r}
    obtain ⟨v,hv,w,hw,e⟩ := Submodule.mem_sup.mp hr
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hw
    have hn : c ≠ 0 := by
      intro eq
      rw [eq,zero_smul,add_zero] at e
      exact hd (dr ▸ h r (e ▸ hv))
    have hy : c • p ∈ V ⊔ Submodule.span ℝ {r} := by
      rw [← add_sub_cancel_left v (c • p),e]
      exact Submodule.sub_mem _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
        (Submodule.mem_sup_left hv)
    have ht := (V ⊔ Submodule.span ℝ {r}).smul_mem c⁻¹ hy
    rw [inv_smul_smul₀ hn] at ht
    exact ht
  intro q hq
  obtain ⟨v,hv,w,hw,rfl⟩ := Submodule.mem_sup.mp (incl hq)
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hw
  have hv' := h v hv
  by_cases ha : a = 0
  · rw [ha,zero_smul,add_zero]
    exact Finset.mem_insert_of_mem hv'
  have eq : (a • r).natDegree = d := (natDegree_smul r ha).trans dr
  have ne : v.natDegree ≠ (a • r).natDegree := fun e => hd ((e.trans eq) ▸ hv')
  rcases ne.lt_or_gt with e|e
  · rw [natDegree_add_eq_right_of_natDegree_lt e,eq]
    exact Finset.mem_insert_self _ _
  · rw [natDegree_add_eq_left_of_natDegree_lt e]
    exact Finset.mem_insert_of_mem hv'

theorem step {V : Space ℝ} {s : Finset ℕ} {p f g r : ℝ[X]} {a b d : ℕ} {l : List Step}
    (h : Covered V s) (hd : d ∉ s) (hf : f ∈ V) (hg : g ∈ V)
    (df : f.natDegree = a) (dg : g.natDegree = b)
    (hr : r ∈ V ⊔ Submodule.span ℝ {f*g}) (dr : r.natDegree = d)
    (next : Covered (V ⊔ Submodule.span ℝ {f*g}) (insert d s) →
      Trace (V ⊔ Submodule.span ℝ {f*g}) l p) : Trace V ((a,b,d) :: l) p :=
  .gate hf hg df dg hr dr (fun q hq e => hd (e ▸ h q hq)) (next (grow h hd hr dr))

theorem Trace.smul {V : Space ℝ} {l : List Step} {p : ℝ[X]} (h : Trace V l p)
    (c : ℝ) : Trace V l (c • p) := by
  induction h with
  | finish hp => exact .finish (Submodule.smul_mem _ c hp)
  | gate hf hg a b hr d fresh _ ih => exact .gate hf hg a b hr d fresh ih

private lemma map_step (T : ℝ[X] →ₐ[ℝ] ℝ[X]) (V : Space ℝ) (f g : ℝ[X]) :
    (V ⊔ Submodule.span ℝ {f*g}).map T.toLinearMap =
    V.map T.toLinearMap ⊔ Submodule.span ℝ {T f*T g} := by
  rw [Submodule.map_sup,Submodule.map_span,Set.image_singleton]
  simp only [AlgHom.toLinearMap_apply,map_mul]

theorem Trace.map {V : Space ℝ} {l : List Step} {p : ℝ[X]} (h : Trace V l p)
    (T : ℝ[X] →ₐ[ℝ] ℝ[X]) (hd : ∀ q, (T q).natDegree = q.natDegree) :
    Trace (V.map T.toLinearMap) l (T p) := by
  induction h with
  | finish hp => exact .finish ⟨_,hp,rfl⟩
  | @gate V p f g r a b d l hf hg df dg hr dr fresh _ ih =>
    rw [map_step] at ih
    refine .gate (f:=T f) (g:=T g) (r:=T r) ⟨_,hf,rfl⟩ ⟨_,hg,rfl⟩
      ((hd f).trans df) ((hd g).trans dg) ?_ ((hd r).trans dr) ?_ ih
    · rw [← map_step]
      exact ⟨_,hr,rfl⟩
    · rintro _ ⟨q,hq,rfl⟩
      exact (hd q).trans_ne (fresh _ hq)

theorem Trace.dilate {l : List Step} {p : ℝ[X]} (h : Trace (inputs ℝ) l p)
    {s : ℝ} (hs : s ≠ 0) : Trace (inputs ℝ) l (p.comp (C s*X)) := by
  let T : ℝ[X] →ₐ[ℝ] ℝ[X] := aeval (C s*X)
  have d (q : ℝ[X]) : (T q).natDegree = q.natDegree := by
    unfold T
    rw [← comp_eq_aeval,natDegree_comp,natDegree_C_mul_X s hs,mul_one]
  have e : (inputs ℝ).map T.toLinearMap = inputs ℝ := by
    unfold inputs
    rw [Submodule.map_span,Set.image_insert_eq,Set.image_singleton]
    simp only [AlgHom.toLinearMap_apply,map_one,T,aeval_X,← smul_eq_C_mul]
    apply le_antisymm
    · apply Submodule.span_le.mpr
      intro q hq
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hq
      rcases hq with rfl|rfl
      · exact Submodule.subset_span (by simp)
      · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · apply Submodule.span_le.mpr
      intro q hq
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hq
      rcases hq with rfl|rfl
      · exact Submodule.subset_span (by simp)
      · have m : s • (X:ℝ[X]) ∈ Submodule.span ℝ ({1,s • X} : Set ℝ[X]) :=
          Submodule.subset_span (by simp)
        have back := Submodule.smul_mem _ s⁻¹ m
        rw [inv_smul_smul₀ hs] at back
        exact back
  rw [comp_eq_aeval,← e]
  exact h.map T d

#print axioms Trace.computes
#print axioms grow
#print axioms Trace.dilate
end
end Ch6Upper.Plane56.Word
