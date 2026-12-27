module

public import FixedXC.GridQuad
public import FixedXC.SpatialWeakGrid
public import Mathlib.Data.Nat.Log

/-! A product of the two interval constructions suffices for all affine tests on the grid. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace FixedXC

namespace Spatial.Grid
open PolygonXC PolygonXC.Share
variable {N n k : ℕ}

private theorem separated (e : Fin n ≃ Index N) (hn : 0 < N)
    (j : Test (point ∘ e)) :
    ∃ f g : Fin N → ℝ, Quad f ∧ Quad g ∧ (∀ i, 0 ≤ f i) ∧ (∀ i, 0 ≤ g i) ∧
      ∀ i, testColumn (point ∘ e) i j = f (e i).1 + g (e i).2 := by
  let _ : NeZero N := ⟨hn.ne'⟩
  obtain ⟨F,hF⟩ := test_forms (point ∘ e)
  let a := F j ![1,0,0,0]
  let b := F j ![0,1,0,0]
  let c := F j ![0,0,1,0]
  let d := F j vertical
  let X (i : Fin N) : ℝ := b*i.val + d*(i.val:ℝ)^2
  let Y (i : Fin N) : ℝ := c*i.val + d*(i.val:ℝ)^2
  have h (i) : testColumn (point ∘ e) i j = a + X (e i).1 + Y (e i).2 := by
    rw [hF,hom]
    let x : ℝ := (e i).1.val
    let y : ℝ := (e i).2.val
    have he : lift (e i) = ![1,0,0,0] + x • (![0,1,0,0] : Row 4) +
        y • (![0,0,1,0] : Row 4) + (x^2+y^2) • vertical := by
      funext k
      fin_cases k <;> simp [lift, row, x, y, vertical]
    simp only [Function.comp_apply,he,map_add,map_smul,smul_eq_mul]
    dsimp only [X,Y,a,b,c,d,x,y]
    ring
  obtain ⟨s,_,hs⟩ := Finset.univ.exists_min_image X Finset.univ_nonempty
  refine ⟨fun i => X i - X s, fun i => a + X s + Y i,
    ⟨-X s,b,d,fun i => ?_⟩,⟨a + X s,c,d,fun i => ?_⟩,
    fun i => sub_nonneg.mpr (hs i (Finset.mem_univ _)),fun i => ?_,fun i => ?_⟩
  · unfold X; ring
  · unfold Y; ring
  · have hp := (j.property (e.symm (s,i))).trans_eq (h _)
    simpa only [Equiv.apply_symm_apply] using hp
  · rw [h]; ring

theorem grid_width (e : Fin n ≃ Index N) (hn : 0 < N) (hk : 0 < k) (hs : N ≤ 2^k) :
    Width (testColumn (point ∘ e)) (4*k) := by
  choose f g hf hg hp hq he using separated e hn
  obtain ⟨U,hU,hu⟩ := quad_width hk hs (fun i j => f j i) (fun i j => hp j i) hf
  obtain ⟨V,hV,hv⟩ := quad_width hk hs (fun i j => g j i) (fun i j => hq j i) hg
  let A : Dictionary (Fin n) (Fin (2*k)) := ⟨fun i => U (e i).1,fun i => hU _⟩
  let B : Dictionary (Fin n) (Fin (2*k)) := ⟨fun i => V (e i).2,fun i => hV _⟩
  refine (A.join B).width (by simp; omega) (fun j => ?_)
  obtain ⟨a,ha,ha'⟩ := hu j
  obtain ⟨b,hb,hb'⟩ := hv j
  exact ⟨Sum.elim a b,Sum.rec ha hb,fun i => by
    rw [Fintype.sum_sum_type]
    exact (he j i).trans (congrArg₂ (· + ·) (ha' _) (hb' _))⟩

end Spatial.Grid

end FixedXC
