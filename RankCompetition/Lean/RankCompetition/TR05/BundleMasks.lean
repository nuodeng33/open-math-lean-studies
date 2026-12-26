module

public import RankCompetition.TR05.BandBounds

/-!
Transport a mixed test on a collection of squarefree monomials.
An inclusion of the output rows suffices and the free coordinates
can be permuted independently of the output labels.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Bundles

open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
open RankCompetition.TR05.Confluence RankCompetition.TR05.Confluence.Band

variable {A B R S : Type} (e : A ≃ B)

theorem value (t : Finset A) (x : B → ℝ) :
    Chart.m (t.map e.toEmbedding) x = Chart.m t (x ∘ e) := by
  rw [Chart.m,Chart.m,prod_map]
  rfl

theorem deriv (t : Finset A) (x y : B → ℝ) :
    Chart.d (t.map e.toEmbedding) x y = Chart.d t (x ∘ e) (y ∘ e) := by
  rw [Chart.d,Chart.d,sum_map]
  refine sum_congr rfl fun i _ => ?_
  rw [← map_erase,value];rfl

theorem polar_value (t : Finset A) (x y z : B → ℝ) :
    Chart.dd (t.map e.toEmbedding) x y z = Chart.dd t (x ∘ e) (y ∘ e) (z ∘ e) := by
  rw [Chart.dd,Chart.dd,sum_map]
  refine sum_congr rfl fun i _ => ?_
  rw [← map_erase,deriv];rfl

def turn (z : Jet A) : Jet B := (z.1 ∘ e.symm,z.2 ∘ e.symm)
def back (u : Local B) : Local A := ((u.1.1,u.1.2 ∘ e),u.2 ∘ e)

variable {C : Chart A R} {E : Chart B S} {k : ℕ}

theorem read (q : R) (r : S) (h : E.mask r = (C.mask q).map e.toEmbedding)
    (z : Jet A) (u : Local B) :
    main E (turn e z) u r = main C z (back e u) q := by
  simp only [main_formula,tangent_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    Chart.val,Chart.der_apply,Chart.hess,h,value,deriv,polar_value,turn,back,
    Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id]

theorem transport (h : ∀ q, ∃ r, E.mask r = (C.mask q).map e.toEmbedding)
    (hf : Fits C k) : Fits E k := by
  obtain ⟨z,hz⟩ := hf
  refine ⟨fun i => turn e (z i),?_⟩
  intro w hw
  have ht : (fun i => back e (w i)) = 0 := by
    apply hz
    funext q
    obtain ⟨r,hr⟩ := h q
    simpa only [Finset.sum_apply,read e q r hr,Pi.zero_apply] using congrFun hw r
  funext i
  have he : back e (w i) = 0 := congrFun ht i
  refine Prod.ext (Prod.ext (congrArg (fun u => u.1.1) he) ?_) ?_
  · funext b
    obtain ⟨a,rfl⟩ := e.surjective b
    exact congrFun (congrArg (fun u => u.1.2) he) a
  funext b
  obtain ⟨a,rfl⟩ := e.surjective b
  exact congrFun (congrArg Prod.snd he) a

end RankCompetition.TR05.Bundles
