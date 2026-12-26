module

public import RankCompetition.NR01.ShadowPerimeterCap
public import RankCompetition.NR01.ShadowInvisible

/-!
# Selecting representatives opposite a completely visible lift
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Cubic

open Gon

variable {n : ℕ}

open Slice

variable {r d : ℕ} {W : Submodule ℝ (Fin r → ℝ)} {b : Fin r → ℝ}

variable {V T : Submodule ℝ (Fin r → ℝ)} [NeZero n] {p : Pair n r} {i : Fin n}


theorem Side.full_equiv (hs : Side p V) (hn : 3 ≤ n)
    (hv : Fintype.card (Points (normal p V) p.base) = n) :
    ∃ f : Fin n ≃ Points (normal p V) p.base, ∀ i, (f i).val = p.H i := by
  obtain ⟨e,he⟩ := hs.selected hn
  have hbij := (Fintype.bijective_iff_injective_and_card e).mpr
    ⟨e.injective,by rw [Fintype.card_fin,hv]⟩
  exact ⟨Equiv.ofBijective e hbij,fun i => he.corner hs hn (fun v _ => hbij.2 v) _ (he i)⟩

variable {e : Fin n ↪ Points (normal p V) p.base}

theorem Selected.picture (h : Selected p V e) (hs : Side p V) (hn : 3 ≤ n) :
    Nonempty (Picture n (normal p V) p.base) := by
  have he (i : Fin n) : p.project (e i).val = root i := by
    rw [Pair.project,LinearMap.comp_apply,h i,point_column hn]
  refine ⟨⟨V,p.mass,p.project,fun _ => Iff.rfl,
    fun x => ((hs.feasible hn _).mp x.property.1).1,
    fun x => ((hs.feasible hn _).mp x.property.1).2.1,univ.image e,
    by rw [card_image_of_injective _ e.injective,card_univ,Fintype.card_fin],?_,?_⟩⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    rw [he,is_root]
  intro x hx y hy eq
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  obtain ⟨j,_,rfl⟩ := mem_image.mp hy
  exact congrArg e (root_inj n ((he i).symm.trans (eq.trans (he j))))

omit [NeZero n] in
theorem one_pivot (hW : NoRay W) {x : Points W b} (h : BasisSet W (active x.val))
    {s : Fin r} (hs : s ∈ active x.val) :
    ∃ y : Points W b, s ∉ active y.val ∧ (active x.val).erase s ⊆ active y.val := by
  obtain ⟨z,hz⟩ := h.2 (fun i => if i.val=s then 1 else 0)
  have hcoord (i : Fin r) (hi : i ∈ active x.val) :
      z.val i = if i=s then 1 else 0 := congrFun hz ⟨i,hi⟩
  obtain ⟨t,ht,hstep⟩ := Slice.positive_step x.property.1.2 (y := z.val)
    (fun i hi => by rw [hcoord _ (mem_active.mpr hi)];split <;> simp)
  let w := x.val + t • z.val
  have hw : Feasible W b w := by
    refine ⟨?_,hstep⟩
    rw [show w-b = x.val-b+t • z.val by unfold w;abel]
    exact W.add_mem x.property.1.1 (W.smul_mem _ z.property)
  obtain ⟨y,hy,hle⟩ := vertex_min hW hw (-(LinearMap.proj s))
  have hpos : 0 < w s := by simp [w,mem_active.mp hs,hcoord _ hs,ht]
  refine ⟨y,?_,?_⟩
  · intro h'
    change -y.val s ≤ -w s at hle
    rw [mem_active.mp h'] at hle
    linarith
  intro i hi
  obtain ⟨hne,hi'⟩ := mem_erase.mp hi
  apply hy
  simp [w,mem_active.mp hi',hcoord _ hi',hne]

end RankCompetition.NR01.Odd.Cubic
