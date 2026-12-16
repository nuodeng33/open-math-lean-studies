import ParityChartC3TrueGuards
import ParityChartC2Lips

/-! # Intrinsic finite letters, realized in strict open sectors.
Zero tied gates use the physical off convention. A single downward
perturbation moves every such zero off, so no extra letter is needed. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed

set_option maxRecDepth 4096
set_option linter.constructorNameAsVariable false
attribute [local irreducible] pattern H

def ties : Finset Site := Finset.univ.filter (fun i => H i=0)

theorem ties_iff (i : Site) : i∈ties ↔ H i=0 := by
  simp only [ties,Finset.mem_filter,Finset.mem_univ,true_and]

attribute [local irreducible] ties

def OpenMasks (b : OrthonormalBasis (Fin 3) ℝ E3) :=
  {M : Finset Site // M⊆ties ∧ ∃ x : Plane, ∀ i : Site, H i=0 →
    g (planeH b x) i ≠ 0 ∧ (i∈M ↔ 0<g (planeH b x) i)}

noncomputable instance instFintypeOpenMasks (b : OrthonormalBasis (Fin 3) ℝ E3) : Fintype (OpenMasks b) := by
  classical
  unfold OpenMasks
  exact Fintype.ofFinite _

attribute [irreducible] instFintypeOpenMasks

noncomputable def openChoice {b : OrthonormalBasis (Fin 3) ℝ E3} (M : OpenMasks b) : Choice :=
  fun C P => by classical exact decide (∃ i∈M.1, c i=C ∧ p i=P)

theorem site_inj_coord {i j : Site} (hp : p i=p j) (hc : c i=c j) : i=j := by
  have en := encoded i
  exact (encoding_bijective _ _ en.1 en.2.1 en.2.2.1 en.2.2.2.1).unique
    ⟨rfl,rfl⟩ ⟨hp.symm,hc.symm⟩

theorem openChoice_members {b : OrthonormalBasis (Fin 3) ℝ E3} (M : OpenMasks b)
    {i : Site} (hi : H i=0) : i∈pattern (openChoice M) ↔ i∈M.1 := by
  rw [pattern_iff,hi]
  simp only [lt_self_iff_false,true_and,false_or,openChoice,decide_eq_true_eq]
  exact ⟨fun ⟨j,hj,hc,hp⟩ => site_inj_coord hp hc ▸ hj,fun hj => ⟨i,hj,rfl,rfl⟩⟩

theorem openChoice_tied_injective (b : OrthonormalBasis (Fin 3) ℝ E3) :
    Function.Injective (fun M : OpenMasks b => (pattern (openChoice M)).filter (fun i => H i=0)) := by
  intro a a' ha
  apply Subtype.ext
  ext i
  by_cases hi : H i=0
  · have h := congrArg (fun m : Finset Site => i∈m) ha
    simp only [Finset.mem_filter,hi,and_true,openChoice_members a hi,openChoice_members a' hi] at h
    exact Iff.of_eq h
  · have aSub : a.val ⊆ ties := a.property.1
    have aSub' : a'.val ⊆ ties := a'.property.1
    constructor
    · intro hz
      have hh : i∈ties := aSub hz
      exact False.elim (hi ((ties_iff i).mp hh))
    · intro hz
      have hh : i∈ties := aSub' hz
      exact False.elim (hi ((ties_iff i).mp hh))

def offDirection (b : OrthonormalBasis (Fin 3) ℝ E3) : Plane :=
  planeOf b (0,0,-1)

theorem gate_add (U V : Hidden3) (i : Site) : g (U+V) i=g U i+g V i := by
  simp [g,gate]
  ring

theorem offDirection_gate {b : OrthonormalBasis (Fin 3) ℝ E3} (hb : b 0=unitAxis)
    {i : Site} (hi : H i=0) :
    g (planeH b (offDirection b)) i = -(c i:ℝ) := by
  let X : Hidden3 := (0,0,-1)
  have hh := congrArg (fun U => g U i) (reconstruct_hidden (by norm_num : 0<(1:ℝ)) hb X)
  have hz : g (terminal 1 (longOf 1 b X)) i=0 := by
    rw [terminal,ray_height,hi,Int.cast_zero,mul_zero]
  dsimp only at hh
  rw [gate_add,hz,zero_add] at hh
  rw [offDirection,←hh]
  simp [X,g,gate,x]

theorem arbitrary_gate_open_mask {b : OrthonormalBasis (Fin 3) ℝ E3} (hb : b 0=unitAxis)
    (x : Plane) : ∃ M : OpenMasks b, ∀ i : Site, H i=0 →
      (i∈pattern (openChoice M) ↔ 0<g (planeH b x) i) := by
  classical
  let B := ties.filter (fun i => 0<g (planeH b x) i)
  have hB (i : Site) : i∈B ↔ i∈ties ∧ 0<g (planeH b x) i :=
    Finset.mem_filter (s:=ties) (p:=fun j : Site => 0<g (planeH b x) j)
  have hPerturb (i : Site) (t : ℝ) :
      g (planeH b (x+t • offDirection b)) i =
        g (planeH b x) i+t*g (planeH b (offDirection b)) i := by
    rw [planeH_add,planeH_smul,gate_add]
    exact congrArg (g (planeH b x) i+·) (scaled_gate _ _ _)
  have hdir (i : Site) (hi : H i=0) : g (planeH b (offDirection b)) i<0 := by
    rw [offDirection_gate hb hi]
    exact neg_neg_of_pos (by exact_mod_cast Nat.zero_lt_of_lt (encoded i).2.1)
  have hEvt (i : Site) : ∀ᶠ t in 𝓝 (0:ℝ), 0<t → H i=0 →
      g (planeH b (x+t • offDirection b)) i ≠ 0 ∧
       (i∈B ↔ 0<g (planeH b (x+t • offDirection b)) i) := by
    by_cases hp : 0 < g (planeH b x) i
    · have h (t : ℝ) := hPerturb i t
      have hc : Continuous (fun t : ℝ => g (planeH b x) i+t*g (planeH b (offDirection b)) i) := by fun_prop
      have he := tendsto_const_nhds.eventually_lt (hc.continuousAt (x:=0)).tendsto
        (by simpa only [zero_mul,add_zero] using hp)
      filter_upwards [he] with t ht _ hi
      have ht' : 0<g (planeH b (x+t • offDirection b)) i := (hPerturb i t).symm ▸ ht
      have hz : i∈B := (hB i).mpr ⟨(ties_iff i).mpr hi,hp⟩
      exact ⟨ht'.ne',⟨fun _ => ht',fun _ => hz⟩⟩
    · refine Eventually.of_forall (fun t ht hi => ?_)
      have hh : g (planeH b (x+t • offDirection b)) i<0 := by
        rw [hPerturb]
        exact add_neg_of_nonpos_of_neg (le_of_not_gt hp) (mul_neg_of_pos_of_neg ht (hdir i hi))
      refine ⟨hh.ne,?_⟩
      constructor
      · intro hm
        have hz := (hB i).mp hm
        exact False.elim (hp hz.2)
      · exact fun hh' => False.elim (hh.not_gt hh')
  obtain ⟨R,hR,_,hAll⟩ := eventual_small_closed_radius (Filter.eventually_all.mpr hEvt)
    (by norm_num : (0:ℝ)<1)
  let M : OpenMasks b := ⟨B,Finset.filter_subset _ _,x+R • offDirection b,
    fun i hi => hAll R ⟨hR.le,le_rfl⟩ i hR hi⟩
  refine ⟨M,fun i hi => ?_⟩
  rw [openChoice_members M hi]
  change i∈B ↔ _
  exact (hB i).trans (and_iff_right ((ties_iff i).mpr hi))

#print axioms openChoice_tied_injective
#print axioms arbitrary_gate_open_mask


end MAIS.CoinLine.ParityChart
