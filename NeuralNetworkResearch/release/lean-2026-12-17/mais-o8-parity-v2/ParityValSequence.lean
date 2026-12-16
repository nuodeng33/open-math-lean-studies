import Mathlib.Analysis.Real.Hyperreal
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Algebraic.Basic
/-! B.6. No quantifier elimination is needed for the fixed-word
statements: a bad sequence tending to zero already supplies a witness
over a field with a transcendental parameter. -/
noncomputable section
namespace MAIS.CoinLine.Parity.Val
open Hyperreal Filter Polynomial
open scoped Topology

def seqConst : ℝ →+* ℝ* where
  toFun a := ofSeq fun _ => a
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

theorem seq_int (a : ℤ) : (a:ℝ*)=ofSeq (fun _ => (a:ℝ)) := (map_intCast seqConst a).symm

theorem seq_aeval (f : ℕ → ℝ) (p : ℤ[X]) :
    aeval (ofSeq f) p=ofSeq (fun i => aeval (f i) p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add,hp,hq]
    rfl
  | monomial n a =>
    simp only [aeval_monomial,algebraMap_int_eq,Int.coe_castRingHom,seq_int]
    rfl

theorem seq_transcendental {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 0)) (hn : ∀i, f i≠0) :
    Transcendental ℤ (ofSeq f) := by
  rw [transcendental_iff]
  intro p he
  by_contra hp
  rw [seq_aeval] at he
  have hz : ∀ᶠ i in (hyperfilter ℕ : Filter ℕ), aeval (f i) p=0 :=
    Germ.coe_eq.mp (show ofSeq (fun i => aeval (f i) p)=ofSeq (fun _ => 0) from he)
  let q := p.map (Int.castRingHom ℝ)
  have hq : q≠0 := by
    intro hz'
    apply hp
    apply Polynomial.map_injective (Int.castRingHom ℝ) Int.cast_injective
    simpa only [Polynomial.map_zero] using hz'
  let S := {x : ℝ | q.IsRoot x} \ {0}
  have hs : S.Finite := (Polynomial.finite_setOf_isRoot hq).diff
  have h₀ : (0:ℝ)∈Sᶜ := fun h => h.2 rfl
  have hd := (hf.eventually (hs.isClosed.isOpen_compl.mem_nhds h₀)).filter_mono Nat.hyperfilter_le_atTop
  obtain ⟨i,hi,hi'⟩ := (hz.and hd).exists
  apply hi'
  refine ⟨?_,hn i⟩
  change eval (f i) (p.map (Int.castRingHom ℝ))=0
  rw [eval_map]
  exact hi

#print axioms seq_transcendental
end MAIS.CoinLine.Parity.Val
