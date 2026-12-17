module

public import MAISO2Repair
public import MAISO2GridBridge

@[expose] public section

/-! Specialization of both comparison inequalities to the full
denominator-J grid of §4. The rows enumerate finite query/estimate
trees; the columns are legal grid policies and models in their own
graphwise feasible sets. -/
open Set MeasureTheory Filter
open scoped BigOperators Classical ENNReal Topology
namespace MAIS.O2.Radius
noncomputable section
variable {G : Type} [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    {K : G → Type} [∀ i, Fintype (K i)]

variable {Q : Type}
open MAIS.O2.Sparse
variable {P B : Type} [Fintype P] [Fintype B] {W : B → Type} [∀ b, Fintype (W b)]
variable {A : MatrixData K P W} {N : Family K} {δ ζ : ℝ}

variable {J : ℕ} {v : ℝ}

abbrev GridQ (P : Type) [Fintype P] (J : ℕ) (W : B → Type) :=
  Σ b, Grid P J × W b

def send (hJ : 0 < J) : GridQ P J W → Ask P W :=
  fun ⟨b,t,w⟩ => ⟨b,embedGrid hJ t,w⟩

def entry (p : Policy (GridQ P J W)) (b : B) (g : Grid P J) (w : W b) : ℝ :=
  (p ⟨b,g,w⟩).val

def finiteLaw (N : Family K) (A : MatrixData K P W) (δ : ℝ) (hJ : 0 < J) :
    Law (GridQ P J W) K := fun i =>
  {z | z.2 ∈ N i ∧ ∀ b g,
    r (advantage A b (embedGrid hJ g).val i z.2) (entry z.1 b g) ≤ δ}

omit [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G] [Fintype B] in
theorem extend_grid [Nonempty P] (ha : normalized N A) (hd : 0 < δ) (hJ : 0 < J) :
    ∃ nearest : Ask P W → GridQ P J W, ∀ i p x, (p,x) ∈ finiteLaw N A δ hJ i →
      ∃ π, (π,x) ∈ experiment N A δ i ∧
        ∀ q, dist (p (nearest q)) (π q) ≤ repair δ (hGrid P J) := by
  choose pick hpick using mesh_grid (P:=P) hJ
  refine ⟨fun ⟨b,t,w⟩ => ⟨b,pick t,w⟩,?_⟩
  intro i p x hx
  let α := repair δ (hGrid P J)
  have hh : 0 ≤ hGrid P J := by unfold hGrid; positivity
  have hα := repair_unit hd hh
  let z := fun (b : B) t => entry p b (pick t)
  let d := fun (b : B) (t : tasks P) => advantage A b t.val i x
  have hz (b : B) (t : tasks P) : z b t ∈ cube (W b) :=
    ⟨fun w => (p ⟨b,pick t,w⟩).property.1,fun w => (p ⟨b,pick t,w⟩).property.2⟩
  have hy (b : B) (t : tasks P) := blend_mem hα (hz b t) (d b t)
  let π : Policy (Ask P W) := fun ⟨b,t,w⟩ =>
    ⟨blend α (z b t) (d b t) w,(hy b t).1 w,(hy b t).2 w⟩
  refine ⟨π,⟨hx.1,?_⟩,?_⟩
  · intro b t
    change r (d b t) (blend α (z b t) (d b t)) ≤ δ
    apply repaired hd hh
    have htask := (task_lip ha i hx.1 b t.val (embedGrid hJ (pick t)).val
      (hz b t)).trans (hpick t)
    have hb : r (advantage A b (embedGrid hJ (pick t)).val i x) (z b t) ≤ δ :=
      hx.2 b (pick t)
    unfold d
    linarith
  · rintro ⟨b,t,w⟩
    change dist (z b t w) (blend α (z b t) (d b t) w) ≤ α
    rw [Real.dist_eq]
    exact blend_gap hα.1 (hz b t) (d b t) w

theorem finite_game [Nonempty G] [Nonempty P] (ha : active N)
    (hw : normalized N A) (hd : 0 < δ) (hJ : 0 < J) (hv : 0 < v) :
    ∃ (C : ∀ i, Finset (Policy (GridQ P J W) × Table (K i)))
      (D : ∀ i, Finset (Table (K i))),
    (∀ i, Mesh (finiteLaw N A δ hJ i) v (C i)) ∧ (∀ i, Mesh univ v (D i)) ∧
    ∀ ζ ∈ Ico (0:ℝ) (1/2), ∀ n : ℕ,
      Vgame C D ζ n - v - n*(hGrid P J/(δ+hGrid P J)) ≤ R (experiment N A δ) ζ n ∧
      R (experiment N A δ) ζ n ≤ Vgame C D ζ n + ((n:ℝ)+1)*v := by
  choose C hC using fun i => mesh_exists (finiteLaw N A δ hJ i) hv
  choose D hD using fun i => mesh_exists (univ : Set (Table (K i))) hv
  obtain ⟨nearest,h⟩ := extend_grid hw hd hJ
  have hres (i : G) (π : Policy (Ask P W)) (x : Table (K i)) (hx : (π,x) ∈ experiment N A δ i) :
      (π ∘ send hJ,x) ∈ finiteLaw N A δ hJ i :=
    ⟨hx.1,fun b g => hx.2 b (embedGrid hJ g)⟩
  have hb : 0 ≤ repair δ (hGrid P J) := (repair_unit hd (by unfold hGrid; positivity)).1
  exact ⟨C,D,hC,hD,fun ζ hz n =>
    grid_bridge (possible ha A hd.le) hb (send hJ) nearest hres h hC hD hz hv.le n⟩

#print axioms extend_grid
#print axioms finite_game

end
end MAIS.O2.Radius
