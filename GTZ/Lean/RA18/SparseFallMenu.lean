module

public import RA18.SparseFallBound
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-! Sparse determining families have a normalized chart of contact directions. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Decoder
open Matrix Finset Filter Topology Universal Excess
open scoped Classical
variable {ι : Type} [Fintype ι] {r : ℕ}
    {A : Matrix ι (Fin r) ℝ} {w : ι → ℝ} {T : Finset (Finset ι)}

theorem normalized (Q : Law A w)
    {J : Finset (Tests A w)} {p : Tests A w → ℝ}
    (hp : ∀ R ∈ J, 0 < p R)
    (hs : ∀ i, ∑ R ∈ J, p R * paid Q R i ^ 2 = 1) :
    ∃ P : Chart (J.image Subtype.val) A w, P.Unit := by
  let L := J.image Subtype.val
  let z : ↥J → ↥L := fun j => ⟨j.val.val,mem_image_of_mem _ j.property⟩
  have hz : Function.Bijective z := by
    constructor
    · intro j k h
      have hg : j.val.val = k.val.val := congrArg (fun S : L => S.val) h
      exact Subtype.ext (Subtype.ext hg)
    intro S
    obtain ⟨R,hR,he⟩ := mem_image.mp S.property
    exact ⟨⟨R,hR⟩,Subtype.ext he⟩
  let e := Equiv.ofBijective z hz
  let y := fun S : L => (e.symm S).val
  have hy (S : L) : (y S).val = S.val := congrArg Subtype.val (e.apply_symm_apply S)
  let u := fun S => Real.sqrt (p (y S))
  have hv (S) : 0 < p (y S) := hp _ (e.symm S).property
  have hu (S) : u S ^ 2 = p (y S) := Real.sq_sqrt (hv S).le
  let P : Chart L A w :=
    { F := of fun S i => u S * Q.C.F (y S) i
      C := of fun S i => u S * Q.C.C (y S) i
      support := fun S i hi => by simp [Q.C.support (y S) i (by rwa [hy])]
      nz := fun S h => Q.C.nz (y S) (funext (fun i => (mul_eq_zero.mp
        (show u S * Q.C.F (y S) i = 0 from congrFun h i)).resolve_left
          (Real.sqrt_pos.mpr (hv S)).ne'))
      proj := fun S => by
        obtain ⟨x,hx⟩ := Q.C.proj (y S)
        refine ⟨u S • x,?_⟩
        rw [mulVec_smul,← hx]
        rfl
      orth := fun S x => by
        simp only [of_apply,← mul_sub,mul_assoc,← mul_sum,Q.C.orth,mul_zero]
      energy := fun S => by
        simp only [sq,of_apply,mul_pow,← mul_sum]
        rw [show (∑ i, Q.C.C (y S) i ^ 2) = _ from Q.C.energy (y S),mul_sum]
        exact sum_congr rfl fun _ _ => by ring
      inside := fun S i h => by
        rw [of_apply,of_apply,Q.C.inside (y S) i (by rwa [hy])];ring }
  refine ⟨P,?_⟩
  intro i
  calc
    (∑ S : L, P.F S i ^ 2) =
        ∑ R : J, p R.val * paid Q R.val i ^ 2 := by
      refine Fintype.sum_equiv e.symm _ _ (fun S => ?_)
      simp only [P,of_apply,mul_pow,hu]
      rfl
    _ = 1 := (sum_attach J (fun R => p R * paid Q R i ^ 2)).trans (hs i)

theorem sparse_normalized (hm : Minimum A w) :
    ∃ T : Finset (Finset ι), T ⊆ tightSets A w ∧ T.card ≤ Fintype.card ι ∧
       Best (scaled A w) T w ∧ ∃ P : Chart T A w, P.Unit := by
  obtain ⟨Q⟩ := exists_law hm
  obtain ⟨J,p,hc,hp,hs⟩ := sparse_law Q
  refine ⟨J.image Subtype.val,?_,card_image_le.trans hc,recovered Q hp hs,normalized Q hp hs⟩
  intro S h
  obtain ⟨R,_,rfl⟩ := mem_image.mp h
  exact R.property

end RA18.Weight.Decoder
