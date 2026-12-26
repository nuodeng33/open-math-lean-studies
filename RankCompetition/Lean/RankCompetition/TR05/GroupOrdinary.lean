import RankCompetition.TR05.GroupTest
import RankCompetition.TR05.Chart
import NLA.Proofs.TR06.ModelRegularity

/-!
Generic identifiability supplies a regular real ordinary tuple in
the common chart. We only use its directional kernel, before collision.
-/

set_option autoImplicit false
noncomputable section

open NLA.Statements.TR06 NLA.TR06.Segre Finset
open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
namespace RankCompetition.TR05.Pair.Block

variable {d r : ℕ} {n : Fin d → ℕ} {p : Entry n} (S : Finset (Fin d))


open MeasureTheory NLA.Proofs.TR06.Model

def pivotRows (w : Space p r) : NLA.TR06.OrderedPivotData (anchors p r) :=
  fun i => (amps w i,fun l => w ⟨i,some l⟩)

def Ordinary (w : Space p r) : Prop :=
  ∀ v : Space p r, (∀ q, HasDerivAt
    (fun s : ℝ => NLA.TR06.Segre.sum (anchors p r) (w+s • v) q) 0 0) → v = 0

theorem ordinary_of_regular (w : Space p r) (h : RegularDecomposition (summands (anchors p r) w))
    (hn : ∀ i, amps w i ≠ 0) (j : Fin d) : Ordinary w := by
  have hi := (regularDecomposition_decoder_iff (anchors p r) j (pivotRows w) hn).mp h
  intro v hv
  let F := NLA.TR06.pivotSum (anchors p r)
  let L (s : ℝ) := pivotRows w + s • pivotRows v
  have hd : HasDerivAt L (pivotRows v) 0 := by
    simpa [L] using ((hasDerivAt_id (0:ℝ)).smul_const (pivotRows v)).const_add (pivotRows w)
  have hF := ((NLA.TR06.contDiff_pivotSum (anchors p r) 1).differentiable
    one_ne_zero (L 0)).hasFDerivAt.comp_hasDerivAt (0:ℝ) hd
  have hL : L 0 = pivotRows w := by simp [L]
  rw [hL] at hF
  have hz : fderiv ℝ F (pivotRows w) (pivotRows v) = 0 := by
    ext q
    have ht := (PiLp.hasFDerivAt_apply (𝕜:=ℝ) 2 (F (L 0)) q).comp_hasDerivAt
      (0:ℝ) hF
    exact ht.unique (hv q)
  have he : pivotRows v = 0 := hi (hz.trans (map_zero _).symm)
  ext ⟨i,k⟩
  cases k with
  | none => exact congrArg Prod.fst (congrFun he i)
  | some k => exact congrFun (congrArg Prod.snd (congrFun he i)) k

theorem ordinary_point (p : Entry n) (hd : 0 < d) (hn : ∀ i, 0 < n i) (hr : 2 ≤ r)
    (hg : GenericComplexIdentifiable n r) :
    ∃ w : Space p r, (∀ i, amps w i ≠ 0) ∧ Ordinary w := by
  obtain ⟨W,_,ha,hg'⟩ := good_output_set hd hn hr hg (anchors p r)
  let U := {w : Space p r | ∀ i, amps w i ≠ 0}
  have ho : IsOpen U := by
    have e : U = ⋂ i : Fin r, {w : Space p r | w (time p i) ≠ 0} := by
      ext; simp [U,amps]
    rw [e]
    exact isOpen_iInter_of_finite (fun i => isOpen_ne_fun (PiLp.continuous_apply 2 _ _)
      continuous_const)
  have hU : U.Nonempty := ⟨WithLp.toLp 2 (fun _ => 1),fun _ => one_ne_zero⟩
  obtain ⟨w,hw,hy⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (IsOpen.measure_pos volume ho hU).ne' (ae_restrict_of_ae ha)
  have hf : Decomposition (NLA.TR06.Segre.sum (anchors p r) w) (summands (anchors p r) w) :=
    (decomposes_iff _ _).mpr (decomposes_decoded hd _ _ hw)
  exact ⟨w,hw,ordinary_of_regular w (each_regular (hg' _ hy ⟨_,hf⟩) hf) hw ⟨0,hd⟩⟩

end RankCompetition.TR05.Pair.Block
