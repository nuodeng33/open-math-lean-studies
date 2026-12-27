module

public import RA18.ExcessNear
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-! Contact witnesses in the weighted output space. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Excess
open Matrix Finset Filter Topology Universal
open scoped Classical
variable {ι : Type} [Fintype ι] {r : ℕ}
    {A : Matrix ι (Fin r) ℝ} {w : ι → ℝ}


variable {T : Finset (Finset ι)}

structure Chart (T : Finset (Finset ι)) (A : Matrix ι (Fin r) ℝ) (w : ι → ℝ) where
  F : Matrix ↥T ι ℝ
  C : Matrix ↥T ι ℝ
  support : ∀ (S : T) i, i ∉ S.val → F S i = 0
  nz : ∀ S, F S ≠ 0
  proj : ∀ S, ∃ x : Fin r → ℝ, C S = scaled A w *ᵥ x
  orth : ∀ S (x : Fin r → ℝ), ∑ i, (F S i - C S i) * (scaled A w *ᵥ x) i = 0
  energy : ∀ S, sq (C S) = ∑ i, w i * F S i ^ 2
  inside : ∀ (S : T) i, i ∈ S.val → C S i = w i * F S i

theorem make_pair (ha : Function.Injective A.mulVec) (hw : ∀ i, 0 < w i)
    (S : Finset ι) (hi : Wins A w S) (ho : loss A w S) :
    ∃ f c, Test A w S f c ∧ (∃ x, c = scaled A w *ᵥ x) ∧
      sq c = ∑ i, w i * f i ^ 2 := by
  obtain ⟨x,hx,hg⟩ := ho
  have hz := le_antisymm hg (sub_nonneg.mpr (hi x))
  let f := fun i => if i ∈ S then (A *ᵥ x) i / Real.sqrt (w i) else 0
  let c := scaled A w *ᵥ x
  have hp : sq c = ∑ i, w i * f i ^ 2 := by
    have he (i) : w i * f i ^ 2 =
        if i ∈ S then ((A *ᵥ x) i)^2 else 0 := by
      simp only [f]
      split
      · rw [div_pow,Real.sq_sqrt (hw i).le]; field_simp [(hw i).ne']
      ring
    simp_rw [he]
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,scaled_sq A hw]
    exact (sub_eq_zero.mp hz).symm
  have hn : f ≠ 0 := by
    intro he
    have hh := (scaled_sq A hw x).symm.trans hp
    simp [he] at hh
    exact (cost_pos ha hw hx).ne' hh
  refine ⟨f,c,⟨fun i h => ite_eq_right h,hn,?_,hp.le⟩,⟨x,rfl⟩,hp⟩
  intro y
  have hv := gap_translate (fun u => sub_nonneg.mpr (hi u)) hz y 1
  rw [one_smul] at hv
  have he : 2 * (∑ i, (f i - c i) * (scaled A w *ᵥ y) i) =
      gap A w S (y+x) - gap A w S y - gap A w S x := by
    simp only [Joint.gap_as_sum,mulVec_add,Pi.add_apply,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [show c i = _ from scaled_apply A w x i,scaled_apply]
    unfold f Joint.select
    have h := Real.sqrt_pos.mpr (hw i)
    split <;> field_simp <;> ring_nf <;> rw [Real.sq_sqrt (hw i).le] <;> ring
  linarith only [he,hv,hz]

theorem Local.chart (hm : Local T A w) : Nonempty (Chart T A w) := by
  have hh (S : T) := make_pair hm.full hm.pos S.val (hm.tight _ S.property)
    (hm.obstruction _ S.property)
  choose f c h using hh
  refine ⟨⟨of f,of c,fun S => (h S).1.support,fun S => (h S).1.nz,fun S => (h S).2.1,
    fun S => (h S).1.orth,fun S => (h S).2.2,?_⟩⟩
  intro S
  obtain ⟨_,_,_,_,hv⟩ := (h S).1.exact_fit (hm.rank _ S.property)
    hm.full hm.pos (hm.tight _ S.property)
  exact hv

namespace Chart
variable (P : Chart T A w)

def M : Matrix ↥T ι ℝ := of fun S i => P.F S i ^ 2
def B : Matrix ↥T ι ℝ := P.F - P.C

theorem bc (S R : T) : (∑ i, P.B S i * P.C R i) = 0 := by
  obtain ⟨x,hx⟩ := P.proj R
  rw [hx]
  exact P.orth S x

theorem bon (S : T) (i : ι) (h : P.F S i ≠ 0) :
    P.B S i = (1-w i) * P.F S i := by
  have hi : i ∈ S.val := Classical.byContradiction fun hh => h (P.support S i hh)
  change P.F S i - P.C S i = _
  rw [P.inside S i hi]
  ring

end Chart

end RA18.Weight.Excess
