module

public import RankCompetition.TR05.Confluent

/-!
A free point and its velocity can always fill two remaining dimensions
in a Segre chart. A generic axis path through the parameter box gives
a coordinate edge where the projected values are independent.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Confluence.Band

open RankCompetition.TR05.Group RankCompetition.TR05.Group.Chart
variable {K Q : Type}

variable (C : Chart K Q)

def hybrid (x y : Pt K) (s : Finset K) : Pt K := fun i => if i ∈ s then y i else x i

theorem step (x y : Pt K) (s : Finset K) (i : K) :
    C.val (hybrid x y (insert i s)) = C.val (hybrid x y s) +
      C.der (hybrid x y s) (hybrid x y (insert i s) - hybrid x y s) := by
  let z := hybrid x y s
  let t := hybrid x y (insert i s)
  have he (j : K) (hj : j ≠ i) : t j = z j := by simp [t,z,hybrid,hj]
  funext q
  change m (C.mask q) t = m (C.mask q) z + Chart.d (C.mask q) z (t-z)
  by_cases h : i ∈ C.mask q
  · have hm : m ((C.mask q).erase i) t = m ((C.mask q).erase i) z :=
      prod_congr rfl (fun j hj => he j (mem_erase.mp hj).1)
    have ht (w) : m (C.mask q) w = w i * m ((C.mask q).erase i) w :=
      (mul_prod_erase _ w h).symm
    rw [ht,ht,hm,Chart.d,sum_eq_single_of_mem i h]
    · simp only [Pi.sub_apply];ring
    intro j _ hj
    simp [he j hj]
  have hm : m (C.mask q) t = m (C.mask q) z :=
    prod_congr rfl fun j hj => he j (ne_of_mem_of_not_mem hj h)
  rw [hm,Chart.d,sum_eq_zero,add_zero]
  intro j hj
  simp [he j (ne_of_mem_of_not_mem hj h)]

variable [Fintype K] [Fintype Q]

theorem edge (L R : (Q → ℝ) →ₗ[ℝ] ℝ) (x y : Pt K)
    (hl : L (C.val x) ≠ 0) (hr : R (C.val x) = 0) (hy : R (C.val y) ≠ 0) :
    ∃ z v : Pt K, L (C.val z) ≠ 0 ∧ R (C.val z) = 0 ∧ R (C.der z v) ≠ 0 := by
  have h (s : Finset K) (_ : s ∈ univ) :
      General (fun w => L (C.val (hybrid x w s)) ≠ 0) := by
    have hp : PMap (fun w => hybrid x w s) := by
      apply poly_pi
      intro i
      by_cases hi : i ∈ s
      · simp only [hybrid,ite_eq_left hi]
        exact IsPoly.linear (LinearMap.proj i : Pt K →ₗ[ℝ] ℝ)
      simp only [hybrid,ite_eq_right hi]
      exact IsPoly.const _
    exact ⟨_,C.poly_val hp L,⟨x,by change L (C.val (hybrid x x s)) ≠ 0; rw [show hybrid x x s = x by ext; simp [hybrid]];exact hl⟩,fun _ h => h⟩
  have g : General (fun w => R (C.val w) ≠ 0) :=
    ⟨_,C.poly_val PMap.id R,⟨y,hy⟩,fun _ h => h⟩
  obtain ⟨w,hw,hw'⟩ := (g.and (General.all univ (P:=fun s w =>
    L (C.val (hybrid x w s)) ≠ 0) h)).some
  by_contra! hn
  have hz (s : Finset K) : R (C.val (hybrid x w s)) = 0 := by
    induction s using Finset.induction with
    | empty => rw [show hybrid x w ∅ = x by ext; simp [hybrid]];exact hr
    | @insert i s _ ih =>
      rw [step,map_add,ih,hn _ _ (hw' s (mem_univ _)) ih,add_zero]
  exact hw (by rw [show w = hybrid x w univ by ext; simp [hybrid]];exact hz univ)


variable {D : Type} [AddCommGroup D] [Module ℝ D] [FiniteDimensional ℝ D]

/-- Any injective system can be extended by a value and a derivative. -/
theorem fresh {T : D →ₗ[ℝ] (Q → ℝ)} (hi : Function.Injective T)
    (hd : finrank ℝ D + 2 ≤ Fintype.card Q) :
    ∃ x v : Pt K, ∀ (a : D) (b c : ℝ),
      T a + (b • C.val x + c • C.der x v) = 0 → a = 0 ∧ b = 0 ∧ c = 0 := by
  let s : Finset Bool := univ
  obtain ⟨z,hz⟩ := free_points (s:=s) C.val C.spans hi (by simpa [s] using hd)
  let V := adjoin T s (C.val ∘ z)
  obtain ⟨S,hS⟩ := V.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hz)
  have hs (u) : S (V u) = u := LinearMap.congr_fun hS u
  let f (i : Bool) := (LinearMap.proj (⟨i,mem_univ _⟩ : s)).comp
    ((LinearMap.snd ℝ _ _).comp S)
  have hT (u : D) : S (T u) = (u,0) := by
    have he : V (u,0) = T u := by simp [V,adjoin]
    rw [← he,hs]
  have hzero (i : Bool) (u : D) : f i (T u) = 0 := by simp [f,hT]
  have hv (i : Bool) : S (C.val (z i)) = (0,fun j => if j.val = i then 1 else 0) := by
    let c (j : Bool) : ℝ := if j = i then 1 else 0
    have he : V (0,fun j => c j) = C.val (z i) := by
      rw [show V = adjoin T s (C.val ∘ z) from rfl,adjoin_apply]
      simp [c,ite_smul,s]
    rw [← he,hs]
  obtain ⟨x,v,hx,hr,he⟩ := edge C (f false) (f true) (z false) (z true)
    (by simp [f,hv]) (by simp [f,hv]) (by simp [f,hv])
  refine ⟨x,v,?_⟩
  intro u b c h
  have hc : c = 0 := by
    simpa [hzero,hr,he] using congrArg (f true) h
  have hb : b = 0 := by
    simpa [hzero,hx,hc] using congrArg (f false) h
  exact ⟨hi (by simpa [hb,hc] using h),hb,hc⟩

end RankCompetition.TR05.Confluence.Band
