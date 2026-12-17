module

public import MAISO2Nets

@[expose] public section

/-! Both finite-game estimates with actual derived nets of the grid
experiment. The only transfer obligation is an extension of each legal
grid policy to a legal scalar policy close to repeated nearest queries. -/
open Set MeasureTheory Filter
open scoped BigOperators Classical ENNReal Topology
namespace MAIS.O2.Radius
noncomputable section
variable {G : Type} [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    {K : G → Type} [∀ i, Fintype (K i)]

variable {Q : Type}
variable {T I U : Type} {ζ : ℝ}

variable [Fintype U] {S : Law Q K} {Z : Law U K} {v b : ℝ}
variable {C : ∀ i, Finset (Policy U × Table (K i))} {D : ∀ i, Finset (Table (K i))}

def Vgame (C : ∀ i, Finset (Policy U × Table (K i)))
    (D : ∀ i, Finset (Table (K i))) (ζ : ℝ) (n : ℕ) :=
  value (game (gridMean ζ C) (gridLoss C D) n)

theorem grid_bridge [Nonempty G] (hS : viable S) (hb : 0 ≤ b)
    (encode : U → Q) (nearest : Q → U)
    (restrict : ∀ j π x, (π,x) ∈ S j → (π ∘ encode,x) ∈ Z j)
    (extend : ∀ j p x, (p,x) ∈ Z j → ∃ π, (π,x) ∈ S j ∧
       ∀ q, dist (p (nearest q)) (π q) ≤ b)
    (hC : ∀ i, Mesh (Z i) v (C i)) (hD : ∀ i, Mesh univ v (D i))
    (hz : ζ ∈ Ico (0:ℝ) (1/2)) (hv : 0 ≤ v) (n : ℕ) :
    Vgame C D ζ n - v - n*b ≤ R S ζ n ∧ R S ζ n ≤ Vgame C D ζ n + ((n:ℝ)+1)*v := by
  have hn : Nonempty (Columns C) := by
    obtain ⟨π,i,x,hx⟩ := hS
    obtain ⟨y,hy,_⟩ := (hC i).2 _ (restrict i π x hx)
    exact ⟨⟨i,y,hy⟩⟩
  have ht : Nonempty (Terminals D) := by
    choose z hz _ using fun i => (hD i).2 (zeroTable _) (mem_univ _)
    exact ⟨Classical.arbitrary G,fun i => ⟨z i,hz i⟩⟩
  have hp (a : Columns C) (u : U) : gridMean ζ C a u ∈ Icc (0:ℝ) 1 := freq_unit hz _ _
  have hl (t : Terminals D) (a : Columns C) : gridLoss C D t a ∈ Icc (0:ℝ) 1 :=
    cost_bounds _ _ _
  constructor
  · choose σ hs hq using fun a : Columns C => extend a.1 a.2.val.1 a.2.val.2
      ((hC a.1).1 a.2.val a.2.property)
    refine game_lower hp hl hz hb σ (fun a => a.1) (fun a => a.2.val.2) hs ?_ ?_ n
    · exact fun q => ⟨nearest q,fun a =>
        (freq_lip hz a.2.val.1 (σ a) (nearest q) q).trans (hq a q)⟩
    · intro a
      obtain ⟨t,h⟩ := mesh_report hD hv a
      exact ⟨t,fun i => h i.1 i.2.val.2⟩
  · exact game_upper hS hp hz hv encode (decoded D)
      (fun π j x hx => mesh_world hC hz hv D encode π j x (restrict j π x hx)) n

#print axioms grid_bridge

end
end MAIS.O2.Radius
