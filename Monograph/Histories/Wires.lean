module

public import Histories.Catalogue
public import Histories.Register
public import MatrixCertificates.Degree32RankWitness

/-! Each original 35-weight family uses the declared history and has interior at that history. -/

@[expose] public section

namespace MultiplicationBudget.Histories
open Polynomial MultiplicationBudget.Normal Symbolic Rank32
noncomputable section


def stem : History := [(1,1),(2,2),(4,4),(4,8)]

private theorem common (z : Fin 35 → ℝ) (h : History) (p : Poly)
    (rest :
      let a := (X*X : Poly)
      let b := (a+C (z 0)*X)*(a+C (z 1)*X)
      let c := (b+C (z 2)*X+C (z 3)*a)*(b+C (z 4)*X+C (z 5)*a)
      let d := (b+C (z 6)*X+C (z 7)*a)*(c+C (z 8)*X+C (z 9)*a+C (z 10)*b)
      ∀ V, (1:Poly) ∈ V → Head V 1 X → Head V 2 a → Head V 4 b →
        Head V 8 c → Head V 12 d → Reaches V h p) : Reaches (inputs ℝ) (stem ++ h) p := by
  have one : (1:Poly) ∈ inputs ℝ := Submodule.subset_span (by simp)
  apply head_input.step head_input (by decide)
  intro V i a
  have x := head_input.mono i
  apply (a.add x (by decide) (z 0)).step (a.add x (by decide) (z 1)) (by decide)
  intro W j b
  have x := x.mono j
  have a := a.mono j
  apply ((b.add x (by decide) (z 2)).add a (by decide) (z 3)).step
    ((b.add x (by decide) (z 4)).add a (by decide) (z 5)) (by decide)
  intro U k c
  have x := x.mono k
  have a := a.mono k
  have b := b.mono k
  apply ((b.add x (by decide) (z 6)).add a (by decide) (z 7)).step
    (((c.add x (by decide) (z 8)).add a (by decide) (z 9)).add b (by decide) (z 10)) (by decide)
  intro T l d
  exact rest T (l (k (j (i one)))) (x.mono l) (a.mono l) (b.mono l) (c.mono l) d

theorem wire_labelled (s : Shape) (z : Fin 35 → ℝ) :
    Reaches (inputs ℝ) (labels s) (wire s (fun i => C (z i)) X) := by
  cases s with
  | square16 =>
    apply common z [(4,12),(16,16)]
    intro _ _ _ _ V one x a b c d
    apply ((b.add x (by decide) (z 11)).add a (by decide) (z 12)).step
      ((((d.add x (by decide) (z 13)).add a (by decide) (z 14)).add b
        (by decide) (z 15)).add c (by decide) (z 16)) (by decide)
    intro W i e
    have x := x.mono i
    have a := a.mono i
    have b := b.mono i
    have c := c.mono i
    have d := d.mono i
    apply (((((e.add x (by decide) (z 17)).add a (by decide) (z 18)).add b (by decide)
      (z 19)).add c (by decide) (z 20)).add d (by decide) (z 21)).step
      (((((e.add x (by decide) (z 22)).add a (by decide) (z 23)).add b (by decide)
      (z 24)).add c (by decide) (z 25)).add d (by decide) (z 26)) (by decide)
    intro U j f
    exact read z (j (i one)) (j x.mem) (j a.mem) (j b.mem) (j c.mem) (j d.mem) (j e.mem) f.mem
  | product20 =>
    apply common z [(8,12),(12,20)]
    intro _ _ _ _ V one x a b c d
    apply (((c.add x (by decide) (z 11)).add a (by decide) (z 12)).add b
      (by decide) (z 13)).step
      ((((d.add x (by decide) (z 14)).add a (by decide) (z 15)).add b
        (by decide) (z 16)).add c (by decide) (z 17)) (by decide)
    intro W i e
    have x := x.mono i
    have a := a.mono i
    have b := b.mono i
    have c := c.mono i
    have d := d.mono i
    apply ((((d.add x (by decide) (z 18)).add a (by decide) (z 19)).add b
      (by decide) (z 20)).add c (by decide) (z 21)).step
      (((((e.add x (by decide) (z 22)).add a (by decide) (z 23)).add b (by decide)
      (z 24)).add c (by decide) (z 25)).add d (by decide) (z 26)) (by decide)
    intro U j f
    exact read z (j (i one)) (j x.mem) (j a.mem) (j b.mem) (j c.mem) (j d.mem) (j e.mem) f.mem
  | product24 =>
    apply common z [(12,12),(8,24)]
    intro _ _ _ _ V one x a b c d
    apply ((((d.add x (by decide) (z 11)).add a (by decide) (z 12)).add b
      (by decide) (z 13)).add c (by decide) (z 14)).step
      ((((d.add x (by decide) (z 15)).add a (by decide) (z 16)).add b
        (by decide) (z 17)).add c (by decide) (z 18)) (by decide)
    intro W i e
    have x := x.mono i
    have a := a.mono i
    have b := b.mono i
    have c := c.mono i
    have d := d.mono i
    apply (((c.add x (by decide) (z 19)).add a (by decide) (z 20)).add b (by decide) (z 21)).step
      (((((e.add x (by decide) (z 22)).add a (by decide) (z 23)).add b (by decide)
      (z 24)).add c (by decide) (z 25)).add d (by decide) (z 26)) (by decide)
    intro U j f
    exact read z (j (i one)) (j x.mem) (j a.mem) (j b.mem) (j c.mem) (j d.mem) (j e.mem) f.mem

/-- The open witnesses are programs of the required history. -/
theorem labelled_interior (s : Shape) : (interior (image (labels s))).Nonempty := by
  obtain ⟨U,op,⟨v,hv⟩,includeU⟩ := exact_degree_open_image s
  have sub : U ⊆ image (labels s) := by
    intro x hx
    obtain ⟨z,rfl,hd,_⟩ := includeU x hx
    exact ⟨output s z,⟨wire_labelled s (weights z),hd⟩,rfl⟩
  exact ⟨v,interior_maximal sub op hv⟩

end
end MultiplicationBudget.Histories
