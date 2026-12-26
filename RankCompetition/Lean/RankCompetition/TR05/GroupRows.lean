module

public import RankCompetition.TR05.GroupGeneric

/-!
Project onto coefficient rows using a single linear retraction in
the product formed by the first group of modes. The chosen tangent
direction is an actual direction of the smaller Segre product.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset StructureCompetition.RealProjection
open scoped Classical
namespace RankCompetition.TR05.Group


namespace Chart

variable {K Q I : Type*} [DecidableEq I] (C : Chart K Q) (H : Labels I)

structure Rows (x : I → K → ℝ) : Prop where
  velocity : ∃ l : (Q → ℝ) →ₗ[ℝ] ℝ,
    l (C.der (x H.b) (x H.a)) = 1 ∧ l (C.val (x H.b)) = 0 ∧
      ∀ i ∈ H.s, l (C.val (x i)) = 0
  simple : ∀ t ∈ H.s, ∃ l : (Q → ℝ) →ₗ[ℝ] ℝ,
    l (C.der (x H.b) (x H.a)) = 0 ∧ l (C.val (x H.b)) = 0 ∧
      ∀ i ∈ H.s, l (C.val (x i)) = if i = t then 1 else 0

def two (x y : K → ℝ) : ℝ × ℝ →ₗ[ℝ] (Q → ℝ) where
  toFun z := z.1 • C.der x y + z.2 • C.val x
  map_add' a b := by simp [add_smul]; abel
  map_smul' a b := by simp [smul_add,smul_smul]

theorem make_rows {x : I → K → ℝ}
    (h : Apart (C.two (x H.b) (x H.a)) H.s (C.val ∘ x)) : C.Rows H x := by
  let T := C.two (x H.b) (x H.a)
  let V := adjoin T H.s (C.val ∘ x)
  have hin : Function.Injective V := h
  obtain ⟨S,hS⟩ := V.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hin)
  have hr (z) : S (V z) = z := LinearMap.congr_fun hS z
  have ha : S (C.der (x H.b) (x H.a)) = ((1,0),0) := by
    have he : V ((1,0),0) = C.der (x H.b) (x H.a) := by
      simp [V,adjoin,T,two]
    exact he ▸ hr ((1,0),0)
  have hb : S (C.val (x H.b)) = ((0,1),0) := by
    have he : V ((0,1),0) = C.val (x H.b) := by
      simp [V,adjoin,T,two]
    exact he ▸ hr ((0,1),0)
  have hc (i : I) (hi : i ∈ H.s) :
      S (C.val (x i)) = ((0,0),fun j => if j.val = i then 1 else 0) := by
    let c (j : I) : ℝ := if j=i then 1 else 0
    have he : V (0,fun j => c j) = C.val (x i) := by
      rw [show V = adjoin T H.s (C.val ∘ x) from rfl,adjoin_apply]
      simp [c,ite_smul,hi]
    rw [← he,hr]
    rfl

  constructor
  · refine ⟨(LinearMap.fst ℝ ℝ ℝ).comp ((LinearMap.fst ℝ _ _).comp S),?_,?_,?_⟩
    · simp [ha]
    · simp [hb]
    · intro i hi; simp [hc i hi]
  · intro t ht
    refine ⟨(LinearMap.proj (⟨t,ht⟩ : H.s)).comp ((LinearMap.snd ℝ _ _).comp S),?_,?_,?_⟩
    · simp [ha]
    · simp [hb]
    · intro i hi; simp [hc i hi,eq_comm]

theorem rows [Fintype Q] [Nonempty K]
    (h : 2 + H.s.card ≤ Fintype.card Q) :
    ∃ x : I → K → ℝ, C.Rows H x := by
  have ht : Function.Injective (C.two 0 1) := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    rintro ⟨a,b⟩ hz
    obtain ⟨i⟩ := ‹Nonempty K›
    have hb : b = 0 := by simpa [two] using congrFun hz C.pivot
    have ha : a = 0 := by simpa [two,hb] using congrFun hz (C.site i)
    rw [ha,hb]
    rfl
  obtain ⟨z,hz⟩ := free_points (T:=C.two 0 1) (s:=H.s) C.val C.spans ht
    (by simpa [finrank_prod] using h)
  let x := Function.update (Function.update z H.a 1) H.b 0
  refine ⟨x,C.make_rows H ?_⟩
  rw [show x H.b = 0 by simp [x],show x H.a = 1 by simp [x,H.ne]]
  apply hz.congr
  intro i hi
  have ha : i ≠ H.a := ne_of_mem_of_not_mem hi H.ha
  have hb : i ≠ H.b := ne_of_mem_of_not_mem hi H.hb
  simp [x,ha,hb]

end Chart
end RankCompetition.TR05.Group
