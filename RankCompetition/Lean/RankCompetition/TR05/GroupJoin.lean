module

public import RankCompetition.TR05.GroupKernel
public import RankCompetition.TR05.GroupRows

/-!
Assemble the two groups. Each formal relation is obtained from
the same vanishing differential, with a different linear functional
applied to the first group.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset StructureCompetition.RealProjection
open scoped Classical
namespace RankCompetition.TR05.Group


namespace Chart

variable {K Q M R I : Type*} [DecidableEq I]
variable {C : Chart K Q} {E : Chart M R} {H : Labels I}
variable {A B a b : R → ℝ} {G f : I → R → ℝ} {x z : I → K → ℝ}

omit [DecidableEq I] in
theorem apply_rows
    (h : ∀ l, C.Relation H x z (A l) (B l) (fun i => G i l)
      (a l) (b l) (fun i => f i l))
    (L : (R → ℝ) →ₗ[ℝ] ℝ) :
    C.Relation H x z (L A) (L B) (fun i => L (G i))
      (L a) (L b) (fun i => L (f i)) := by
  unfold Relation at *
  ext q
  have hq :
      C.val (x H.b) q • a + C.der (x H.b) (x H.a) q • b +
        (C.der (x H.b) (z H.b) q • A +
          (C.der (x H.b) (z H.a) + C.hess (x H.b) (x H.a) (z H.b)) q • B) +
        (∑ i ∈ H.s, C.val (x i) q • f i) +
        (∑ i ∈ H.s, C.der (x i) (z i) q • G i) = 0 := by
    ext l
    simpa only [Pi.add_apply,Pi.zero_apply,Pi.smul_apply,smul_eq_mul,
      Finset.sum_apply,mul_comm] using congrFun (h l) q
  have hl := congrArg L hq
  simpa only [Pi.add_apply,Pi.zero_apply,Pi.smul_apply,smul_eq_mul,
    Finset.sum_apply,map_zero,map_sum,map_add,map_smul,mul_comm] using hl

def head (E : Chart M R) (H : Labels I) (y v : I → M → ℝ) (t : I → ℝ) :=
  t H.b • E.val (y H.b) + E.der (y H.b) (v H.a) +
    E.hess (y H.b) (y H.a) (v H.b)

def coeff (E : Chart M R) (y v : I → M → ℝ) (t : I → ℝ) (i : I) :=
  t i • E.val (y i) + E.der (y i) (v i)

def Silent (E : Chart M R) (C : Chart K Q) (H : Labels I)
    (y v : I → M → ℝ) (x z : I → K → ℝ) (t : I → ℝ) : Prop :=
  ∀ l, C.Relation H x z (E.der (y H.b) (y H.a) l) (E.val (y H.b) l)
    (fun i => E.val (y i) l) (E.head H y v t l)
    (E.der (y H.b) (v H.b) l) (fun i => E.coeff y v t i l)

variable {y v : I → M → ℝ} {t : I → ℝ}

theorem Silent.collapse (h : E.Silent C H y v x z t)
    (hy : E.Rows H y) (hx : C.Good H x) :
    (v H.a = 0 ∧ v H.b = 0 ∧ z H.a = 0 ∧ z H.b = 0 ∧ t H.b = 0) ∧
      ∀ i ∈ H.s, v i = 0 ∧ z i = 0 ∧ t i = 0 := by
  have project := apply_rows (C:=C) (H:=H) (x:=x) (z:=z)
    (A:=E.der (y H.b) (y H.a)) (B:=E.val (y H.b)) (G:=E.val ∘ y)
    (a:=E.head H y v t) (b:=E.der (y H.b) (v H.b)) (f:=E.coeff y v t) h
  have hs (i : I) (hi : i ∈ H.s) : z i = 0 := by
    obtain ⟨l,h₁,h₂,h₃⟩ := hy.simple i hi
    exact (project l).ordinary hx hi h₁ h₂ h₃
  obtain ⟨l,h₁,h₂,h₃⟩ := hy.velocity
  have hv := (project l).velocity hx h₁ h₂ h₃
  obtain ⟨ha,hb⟩ := (h E.pivot).pivot hx (by simp) (by simp) (by simp) hs hv
  have ht (p : R) := (h p).last hx ha hb hs
  have hvb : v H.b = 0 := by
    ext k
    simpa using (ht (E.site k)).2.1
  have he : E.head H y v t = 0 := funext (fun p => (ht p).1)
  rw [head,hvb,hess_zero,add_zero] at he
  obtain ⟨htb,hva⟩ := E.tangent_kernel _ _ _ he
  refine ⟨⟨hva,hvb,ha,hb,htb⟩,?_⟩
  intro i hi
  have hi' : E.coeff y v t i = 0 := funext fun p => (ht p).2.2 i hi
  obtain ⟨hti,hvi⟩ := E.tangent_kernel _ _ _ hi'
  exact ⟨hvi,hs _ hi,hti⟩

end Chart
end RankCompetition.TR05.Group
