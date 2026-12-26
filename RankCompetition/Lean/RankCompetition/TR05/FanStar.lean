module

public import RankCompetition.TR05.FanAxis

/-!
Decode the angular derivative at each ordinary site using the images
of its neighbors. The decoding map annihilates no tangent direction.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Fan

open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
open RankCompetition.TR05.Confluence
variable {I J K Q L R M A B : Type}

namespace Vertices
variable {d : ℕ} {n : Fin d → ℕ} {S : Finset (Fin d)} (p : Full n)

def delta (b : B) : B → ℝ := Pi.single b 1

theorem at_delta (b : B) : delta b b = 1 := by simp [delta]

theorem off_delta {b c : B} (h : b ≠ c) : delta c b = 0 := by simp [delta,h]

def readStar (a : Cell n S) (f : Coord p S → B) :
    (B → ℝ) →ₗ[ℝ] (Cell n S → ℝ) where
  toFun u := ∑ i, u (f i) • (point (chart p S) (star p a i) - point (chart p S) a)
  map_add' x y := by simp [add_smul,sum_add_distrib]
  map_smul' x u := by simp [smul_sum,smul_smul]

variable {p} {P : (Cell n S → ℝ) →ₗ[ℝ] (B → ℝ)} {f : Coord p S → B} {a : Cell n S}

theorem star_read (hf : Function.Injective f) (i : Coord p S) (a : Cell n S) :
    readStar p a f (delta (f i)) = point (chart p S) (star p a i) - point (chart p S) a := by
  simp [readStar,delta,Pi.single_apply,hf.eq_iff,ite_smul]

structure Ordinary (p : Full n) (a : Cell n S) (P : (Cell n S → ℝ) →ₗ[ℝ] (B → ℝ))
    (f : Coord p S → B) : Prop where
  zero : P (point (chart p S) a) = 0
  atSite : ∀ i, P (point (chart p S) (star p a i)) = delta (f i)

theorem Ordinary.invert (h : Ordinary p a P f) (hf : Function.Injective f)
    (j : S) (x : Fin (n j)) :
    readStar p a f (P (point (chart p S) (Function.update a j x))) =
      point (chart p S) (Function.update a j x) - point (chart p S) a := by
  rcases alternatives p a j x with he|⟨i,he⟩
  · rw [he,h.zero,map_zero,sub_self]
  rw [he,h.atSite,star_read hf]

theorem unpack [Fintype K] (v : K → ℝ) : v = ∑ i, v i • delta i := by
  ext j
  simp [delta,Finset.sum_apply,Pi.single_apply]

theorem coord_delta (i : Coord p S) : delta i = Pi.single i 1 := by
  ext j
  by_cases h : j = i
  · subst j
    simp [delta]
  simp [delta,h]

theorem Ordinary.recover (h : Ordinary p a P f) (hf : Function.Injective f)
    (v : Coord p S → ℝ) (he : P ((chart p S).der (lift (chart p S) a) v) = 0) :
    v = 0 := by
  have hi : readStar p a f (P ((chart p S).der (lift (chart p S) a) v)) =
      (chart p S).der (lift (chart p S) a) v := by
    rw [unpack v,map_sum,map_sum,map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [map_smul,map_smul,map_smul,coord_delta,at_axis,map_sub,map_sub,h.invert hf,h.invert hf]
    abel
  rw [he,map_zero] at hi
  funext i
  simpa using congrFun hi.symm ((chart p S).site i)

theorem Ordinary.away (h : Ordinary p a P f) (v : Coord p S → ℝ)
    (b : B) (hb : b ∉ Set.range f) :
    P ((chart p S).der (lift (chart p S) a) v) b = 0 := by
  have hm (i : S) (x : Fin (n i)) :
      P (point (chart p S) (Function.update a i x)) b = 0 := by
    rcases alternatives p a i x with he|⟨j,he⟩
    · rw [he,h.zero];rfl
    rw [he,h.atSite,off_delta (fun hh => hb ⟨j,hh.symm⟩)]
  rw [unpack v,map_sum,map_sum,Finset.sum_apply]
  refine sum_eq_zero fun i _ => ?_
  rw [map_smul,map_smul,coord_delta,at_axis,map_sub,Pi.smul_apply,Pi.sub_apply,hm,hm,sub_self,smul_zero]

end Vertices

end RankCompetition.TR05.Fan
