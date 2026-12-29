module

public import RankCompetition.TR05.JetCircuitDeliver
public import RankCompetition.TR05.JetPlaneRelabel

/-!
Free variation of one native mode at any coefficient order strictly below the length of a block.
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

open RankCompetition.TR05.Group.Block Plane
variable {n : Fin d → ℕ} {S : Finset (Fin d)} {J : Type} {b : J → ℕ}

abbrev DataRow (n : Fin d → ℕ) (S : Finset (Fin d)) :=
  ∀ l : S, Fin (n l) → ℝ[X]

def reducedRow (b : J → ℕ) (f : J → DataRow n S) : Arrays b (Digit n S) :=
  fun i k => red (b i) (f i k.1 k.2)

def readBand (T : Three S) (p : Full n) (e : I ≃ Fin (n T.z)) :
    (Cell n S → ℝ) →ₗ[ℝ] (I → Grid (Fin (n T.x)) (Fin (n T.y))) where
  toFun v i a := v (T.address p a.1 a.2 (e i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem grab (hb : ∀ i, 0 < b i) (f : J → DataRow n S) (i : J) (k : ℕ) (hk : k < b i)
    (l : S) (g : Fin (n l) → ℝ[X]) :
    (fun q : Cell n S => (∏ j : S, Function.update (f i) l g j (q j)).coeff k) ∈
      columns (raw n S) hb (reducedRow b f) := by
  let u (t : Fin (n l)) := red (b i) (X^(b i-1-k) * g t)
  let v (t : Fin (n l)) := col (raw n S) hb (reducedRow b f) i ⟨l,t⟩ (u t)
  have he : (fun q : Cell n S => (∏ j : S, Function.update (f i) l g j (q j)).coeff k)
      = ∑ t, v t := by
    funext q
    rw [Finset.sum_apply,sum_eq_single_of_mem (q l) (mem_univ _)]
    · simp only [v,col,mem_raw,ite_true]
      let G (d : Digit n S) := Function.update (f i) l g d.1 d.2
      have hc : (∏ j ∈ (raw n S q).erase ⟨l,q l⟩, reducedRow b f i j) =
          red (b i) (∏ j ∈ (raw n S q).erase ⟨l,q l⟩, G j) := by
        rw [map_prod]
        refine prod_congr rfl ?_
        rintro ⟨y,w⟩ h
        have hy : y ≠ l := by
          rintro rfl
          have hx : q y = w := (mem_raw ..).mp (mem_erase.mp h).2
          subst w
          exact (mem_erase.mp h).1 rfl
        simp only [G,reducedRow,Function.update_of_ne hy]
      have hl : g (q l) = G ⟨l,q l⟩ := by simp [G]
      dsimp only [u]
      rw [hc,← map_mul,hl,mul_assoc,mul_prod_erase _ G (by simp),raw_grid,last_red,
        mul_comm (X^_),coeff_mul_X_pow',ite_eq_left (by omega),show b i-1-(b i-1-k)=k by omega]
    intro t _ hn
    simp [v,col,Ne.symm hn]
  rw [he]
  exact Submodule.sum_mem _ (fun t _ => col_mem (raw n S) hb (reducedRow b f) i ⟨l,t⟩ (u t))

end Circuit

end RankCompetition.TR05.Jet
