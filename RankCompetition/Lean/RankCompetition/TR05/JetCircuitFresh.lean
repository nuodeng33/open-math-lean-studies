module

public import RankCompetition.TR05.JetCircuitSeed
public import RankCompetition.TR05.JetRadial

/-!
A free source supplies every term of its matrix path modulo arbitrary previous columns.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

open RankCompetition.TR05.Group
namespace Circuit
open Polynomial
variable {I A B : Type} {s d r : ℕ}

open RankCompetition.TR05.Confluence

def track (z : Seed A B) (p : A × B) := z.1.1 p.1 * z.1.2 p.2

def extend (x : A → ℝ[X]) (k : ℕ) (a : A) (j : A) :=
  x j + X^k * C (basisPoint a j - (x j).eval 1)

theorem extend_red (x : A → ℝ[X]) (k : ℕ) (a j : A) :
    red k (extend x k a j) = red k (x j) := by
  rw [red_eq]
  exact ⟨C (basisPoint a j - (x j).eval 1),by unfold extend;ring⟩

theorem bend_grid (z : Seed A B) (k : ℕ) (a : A) (b : B) :
    ∃ f : Seed A B, (∀ i ∈ range k, line f i = line z i) ∧ rolling (track f) 1 0 = unitCell a b := by
  let f : Seed A B := ((extend z.1.1 k a,extend z.1.2 k b),0)
  refine ⟨f,?_,?_⟩
  · intro i hi
    funext p
    have he : red k (track f p) = red k (track z p) := by
      simp only [track,f,map_mul,extend_red]
    have hd := X_pow_dvd_iff.mp (red_eq.mp he) i (mem_range.mp hi)
    rw [coeff_sub] at hd
    exact sub_eq_zero.mp hd
  rw [← at_cell]
  funext p
  rw [rolling_eval]
  simp [f,track,extend,outer]

theorem pan (z : Seed A B) (t : ℝ) :
    line ((fun a => taylor t (z.1.1 a),fun b => taylor t (z.1.2 b)),z.2) =
      rolling (track z) t := by
  funext i p
  exact congrArg (fun v : ℝ[X] => v.coeff i)
    (map_mul (taylorAlgHom t) (z.1.1 p.1) (z.1.2 p.2)).symm

variable [Fintype A] [Fintype B]

theorem missing (W : Space A B) (h : finrank ℝ W < Fintype.card A * Fintype.card B) :
    ∃ a b, unitCell a b ∉ W := by
  by_contra! ht
  have hx := (cell_rank (W:=W) (fun _ _ => True) (fun a b _ => ht a b)).rank
  simp at hx
  omega

theorem free_grid (W : Space A B) (m : ℕ)
    (hd : finrank ℝ W + m ≤ Fintype.card A * Fintype.card B) :
    ∃ f : Seed A B, Apart W.subtype (range m) (line f) := by
  induction m with
  | zero =>
    refine ⟨0,apart_iff.mpr ?_⟩
    intro u c hu
    simp only [range_zero,sum_empty,add_zero] at hu
    exact ⟨W.subtype_injective (hu.trans (map_zero _).symm),by simp⟩
  | succ m ih =>
    obtain ⟨p,hp⟩ := ih (by omega)
    let U := adjoin W.subtype (range m) (line p)
    obtain ⟨a,b,hx⟩ := missing U.range (by
      have ht := U.finrank_range_le
      rw [finrank_prod,finrank_pi,Fintype.card_coe,card_range] at ht
      omega)
    obtain ⟨f,he,hf⟩ := bend_grid p m a b
    have ho : rolling (track f) 1 0 ∉ (adjoin W.subtype (range m) (line f)).range := by
      rw [adjoin_congr W.subtype he,hf]
      exact hx
    obtain ⟨t,ht⟩ := slide_advance (F:=track f) (hp.congr he) ho
    exact ⟨((fun a => taylor t (f.1.1 a),fun b => taylor t (f.1.2 b)),f.2),by rw [pan];exact ht⟩

end Circuit

end RankCompetition.TR05.Jet
