import ParityHistC3End
import ParityHistObstruction
/-! Close the paper-level endpoint from the two finite obstructions.
The block lengths do not depend on the longitudinal parameter s. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed
open MAIS.CoinLine.Parity.History
attribute [local irreducible] pattern live
set_option maxRecDepth 4096
open scoped Classical


variable {b : OrthonormalBasis (Fin 3) ℝ E3} {E c η X s m ρ t d M : ℝ} {k : ℕ}


def posCut (b : OrthonormalBasis (Fin 3) ℝ E3) (i : Site) (z : History.Row) : Prop :=
  H i = 0 ∧ g (planeH b z.2.2) i = 0

theorem relaxed_cut (v : History.Row) (a a' : OpenMasks b)
    (ha : relaxed b a v) (ha' : relaxed b a' v) (hne : a ≠ a') :
    ∃ i, posCut b i v := by
  by_contra h
  apply hne
  apply openChoice_tied_injective b
  ext i
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hm,hi⟩
    refine ⟨?_,hi⟩
    by_contra hn
    exact h ⟨i,hi,le_antisymm ((ha' i hi).2 hn) ((ha i hi).1 hm)⟩
  · rintro ⟨hm,hi⟩
    refine ⟨?_,hi⟩
    by_contra hn
    exact h ⟨i,hi,le_antisymm ((ha i hi).2 hn) ((ha' i hi).1 hm)⟩

theorem point_arc (B : PhysicalC3Data η b X m ρ) (x : Plane) (w : Fin k → OpenMasks b)
    (hw : w∈pointWords B.D (relaxed b) k (0,s,x)) :
    History.Arc B.D (relaxed b) s w (History.run B.D w 0 (s,x)) := by
  obtain ⟨z,ht,hz⟩ := (Finset.mem_filter.mp hw).2
  have he : z = History.run B.D w 0 (s,x) := by
    funext i
    induction i using Fin.induction with
    | zero => exact hz
    | succ i ih => rw [(ht.2 i).2,History.run_succ,ih]
  rw [←he]
  exact ⟨ht,point_axis_det B.good ht hz⟩

def FiniteObstructions : Prop :=
  ∀ (b : OrthonormalBasis (Fin 3) ℝ E3), b 0 = unitAxis →
  ∀ X m ρ : ℝ, 0<m → m<sLo → transverseBound≤X → 0≤ρ → ρ<1 →
  ∀ k n : ℕ, 0<k → 0<n →
  ∀ᶠ η in 𝓝 (0:ℝ), 0<η → ∀ B : PhysicalC3Data η b X m ρ, ∀ s∈Icc sLo sHi,
    CutClaim B.D (relaxed b) s (posCut b) k ∧ LoopClaim B.D (relaxed b) s n

theorem few_words_of_finite (h : FiniteObstructions) : FewWords := by
  intro b hb X m ρ E hm hm' hx hr hr' he
  letI : Nonempty (OpenMasks b) := ⟨(arbitrary_gate_open_mask hb 0).choose⟩
  letI : Nonempty Site := ⟨(⟨0,by decide⟩,⟨0,by decide⟩)⟩
  obtain ⟨r,k,N,hrk,hk,hN,h49,he'⟩ := choose_sparse_code he (Fintype.card (OpenMasks b))
    (fun l => Fintype.card (cutKeys (OpenMasks b) Site l)) (Fintype.card Site)
  have hpos := Nat.mul_pos hk hN
  filter_upwards [h b hb X m ρ hm hm' hx hr hr' k (k*N) hk hpos] with η ht hη B s hs
  obtain ⟨hc,hl⟩ := ht hη B s hs
  refine ⟨k*N,hpos,h49,fun x _ => ?_⟩
  have hkt := obstruction_keys hl hc relaxed_cut (point_arc (s:=s) B x)
  exact le_of_mul_le_mul_right ((keyed_count hk hkt hrk).trans he')
    (pow_pos (zero_lt_one.trans_le hrk) _)

theorem paper_of_obstructions_and_single (h : FiniteObstructions)
    (hr : ∀ᶠ η in 𝓝 (0:ℝ), 0 < η → NoSingle η) : PaperStatement :=
  paper_of_few_words_and_single (few_words_of_finite h) hr

#print axioms few_words_of_finite
#print axioms paper_of_obstructions_and_single

end MAIS.CoinLine.ParityChart
