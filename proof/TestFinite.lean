module

public import O2PalomarNumerals

public import TestCPT
public import TestAdaptive

@[expose] public section
open MAIS.O2.Radius MAIS.O2.Sparse Set MeasureTheory Filter
open scoped Classical Topology
namespace IndependentCPT
noncomputable section
variable {V B G : Type} [Fintype V] [Fintype B] [Fintype G] [Nonempty G]
  [MeasurableSpace G] [MeasurableSingletonClass G]
  {pa : G → V → Finset V} {obs : B → Finset V} {u : (V → Bool) → Bool → ℝ}
  {N : Family (Rows pa)} {δ ζ : ℝ}
open IndependentAdaptive

theorem profile_mesh (V : Type) [Fintype V] (J : ℕ) :
    hGrid (Profile V) J = 2 * (4:ℝ)^Fintype.card V / J := by
  norm_num [hGrid,Profile]

def Certified {K : G → Type} [∀ i, Fintype (K i)] {P : Type} [Fintype P]
   {W : B → Type} [∀ b, Fintype (W b)] (M : Family K) (A : MatrixData K P W) (δ : ℝ) : Prop :=
  letI : (1 + 1 : ℕ).AtLeastTwo := o2RealTwoWitness
  
  (∀ (J : ℕ) (v : ℝ) (hJ : 0 < J), 0 < v →
    ∃ (C : ∀ i, Finset (Policy (GridQ P J W) × Table (K i)))
      (D : ∀ i, Finset (Table (K i))),
    (∀ i, Mesh (finiteLaw M A δ hJ i) v (C i)) ∧
    (∀ i, Mesh univ v (D i)) ∧
    ∀ ζ ∈ Ico (0:ℝ) (1/2), ∀ n : ℕ,
      let h := hGrid P J
      let r := minimax (experiment M A δ) ζ n
      Vgame C D ζ n - v - n*(h/(δ+h)) ≤ r ∧ r ≤ Vgame C D ζ n + ((n:ℝ)+1)*v) ∧
  (∃ (C : ColSeq K P W) (D : DataSeq K),
      (∀ k i, Mesh (finiteLaw M A δ (Nat.succ_pos k) i) (meshV k) (C k i)) ∧
      (∀ k i, Mesh univ (meshV k) (D k i)) ∧
      ∀ ζ ∈ Ico (0:ℝ) (1/2), ∀ n : ℕ,
        let vals := fun k => Vgame (C k) (D k) ζ n
        let r := minimax (experiment M A δ) ζ n
        Tendsto vals atTop (𝓝 r) ∧ ∀ t,
          (r < t ↔ ∃ k, high n k (vals k) < t) ∧
          (t < r ↔ ∃ k, t < low P δ n k (vals k)))

theorem certify {K : G → Type} [∀ i, Fintype (K i)] {P : Type} [Fintype P] [Nonempty P]
    {W : B → Type} [∀ b, Fintype (W b)] {M : Family K} {A : MatrixData K P W}
    (ha : active M) (hw : normalized M A) (hd : 0 < δ) : Certified M A δ := by
  have eq (z : ℝ) (hz : z ∈ Ico (0:ℝ) (1/2)) (n : ℕ) :=
    exactly _ (possible ha A hd.le) z hz n
  constructor
  · intro J v hJ hv
    obtain ⟨C,D,hc,hd',h⟩ := finite_game ha hw hd hJ hv
    refine ⟨C,D,hc,hd',fun z hz n => ?_⟩
    exact ⟨(h z hz n).1.trans_eq (eq z hz n).symm, (eq z hz n).trans_le (h z hz n).2⟩
  · obtain ⟨C,D,hc,hd',h⟩ := game_limit ha hw hd
    refine ⟨C,D,hc,hd',fun z hz n => ?_⟩
    dsimp only
    rw [eq z hz n]
    exact h z hz n

theorem original_grid
    (hrank : ∀ i, ∃ rank : V → ℕ, ∀ k, ∀ j ∈ pa i k, rank j < rank k)
    (hu : ∀ y, |u y true - u y false| ≤ 1)
    (ha : active N) (hd : 0 < δ) :
    Certified N (binary pa obs u) δ :=
  certify ha (normalized_DAG pa obs u hrank hu N) hd

theorem zero_right (obs : B → Finset V) (u : (V → Bool) → Bool → ℝ)
    (hc : ∀ i, IsCompact (N i)) (ha : active N)
    (hz : ζ ∈ Ico (0:ℝ) (1/2)) (n : ℕ) :
    ContinuousWithinAt (fun e => minimax (experiment N (binary pa obs u) e) ζ n) (Ici 0) 0 := by
  apply (finite_right hc ha (binary_continuous pa obs u) le_rfl hz n).congr
  · intro e he
    exact exactly _ (possible ha _ he) ζ hz n
  · exact exactly _ (possible ha _ le_rfl) ζ hz n
#print axioms original_grid
#print axioms profile_mesh
#print axioms zero_right
end
end IndependentCPT
