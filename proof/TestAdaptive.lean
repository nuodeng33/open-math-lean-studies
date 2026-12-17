module

public import O2PalomarNumerals

public import MAISO2Binary

@[expose] public section
open MAIS.O2.Radius MAIS.O2.Sparse Set MeasureTheory Filter
open scoped Classical Topology
namespace IndependentAdaptive
noncomputable section
variable {G : Type} [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
  {K : G → Type} [∀ i, Fintype (K i)] {Q : Type}

def losses (S : Law Q K) (u : Payoff Q K) :=
  {c : ℝ | ∃ π i x, (π,x) ∈ S i ∧ u π i x = c}
def risks (S : Law Q K) (ζ : ℝ) (n : ℕ) :=
  {c : ℝ | ∃ g, Plan Q K ζ n g ∧ sSup (losses S g) = c}
def minimax (S : Law Q K) (ζ : ℝ) (n : ℕ) := sInf (risks S ζ n)

theorem exactly [Nonempty G] (S : Law Q K) (hs : viable S)
    (ζ : ℝ) (hz : ζ ∈ Ico (0:ℝ) (1/2)) (n : ℕ) :
    minimax S ζ n = R S ζ n := by
  have ne (g : Payoff Q K) : (losses S g).Nonempty := by
    obtain ⟨π,i,x,hx⟩ := hs
    exact ⟨_,π,i,x,hx,rfl⟩
  have sub : risks S ζ n ⊆ ceilings S ζ n := by
    rintro c ⟨g,hg,rfl⟩
    have bd : BddAbove (losses S g) := by
      refine ⟨1,?_⟩
      rintro y ⟨π,i,x,_,rfl⟩
      exact (hg.bounds hz π i x).2
    exact ⟨g,hg,fun π i x hx => le_csSup bd ⟨π,i,x,hx,rfl⟩⟩
  have nn : (risks S ζ n).Nonempty := by
    obtain ⟨t,g,hg,_⟩ := ceil_nonempty S ζ n
    exact ⟨_,g,hg,rfl⟩
  apply le_antisymm
  · refine le_csInf (ceil_nonempty S ζ n) ?_
    rintro c ⟨g,hg,hc⟩
    have s : sSup (losses S g) ∈ risks S ζ n := ⟨g,hg,rfl⟩
    refine (csInf_le ((ceil_bdd hs hz n).mono sub) s).trans (csSup_le (ne g) ?_)
    rintro y ⟨π,i,x,hx,rfl⟩
    exact hc π i x hx
  · exact le_csInf nn (fun t ht => csInf_le (ceil_bdd hs hz n) (sub ht))

def formula (C : Family K) :=
  letI : (1 + 1 : ℕ).AtLeastTwo := o2RealTwoWitness
  
  1 - (∑ i, if (C i).Nonempty then (1 - Metric.diam (C i)/2)⁻¹ else 0)⁻¹
variable {B V : Type} [Fintype B] [Fintype V]
def candidates (N : Family K) {P : Type} [Fintype P] {W : B → Type} [∀ b, Fintype (W b)]
    (A : MatrixData K P W) (δ : ℝ) :=
  {z : ℝ | ∃ C : Family K, (∃ i x, x ∈ C i) ∧
    (∀ i, ∃ a b : Table (K i), C i ⊆ {a,b}) ∧ (∀ i, C i ⊆ N i) ∧ D A C ≤ δ ∧ formula C = z}

theorem endpoint [Nonempty G] [Nonempty B] (pa : G → V → Finset V)
    (obs : B → Finset V) (u : (V → Bool) → Bool → ℝ)
    (N : Family (Rows pa)) (hc : ∀ i, IsCompact (N i)) (hn : ∃ i x, x ∈ N i)
    {δ : ℝ} (hd : 0 ≤ δ) :
    let A := binary pa obs u
    ∃ t, IsGreatest (candidates N A δ) t ∧
      ∀ ζ ∈ Ico (0:ℝ) (1/2),
        (∀ n, t ≤ minimax (experiment N A δ) ζ n) ∧
        Tendsto (minimax (experiment N A δ) ζ) atTop (𝓝 t) := by
  intro A
  have h : candidates N A δ = floorSet N A δ := by
    ext c
    constructor
    · rintro ⟨C,ha,hs,hsub,hD,rfl⟩
      exact ⟨C,ha,hs,hsub,hD,(ambient (small_compact hs) ha).2⟩
    · rintro ⟨C,ha,hs,hsub,hD,rfl⟩
      exact ⟨C,ha,hs,hsub,hD,(ambient (small_compact hs) ha).2.symm⟩
  obtain ⟨hmax,_,hh⟩ := binary_minimax pa obs u N hc hn hd
  rw [h]
  refine ⟨F N A δ,hmax,?_⟩
  intro ζ hz
  have ee : minimax (experiment N A δ) ζ = R (experiment N A δ) ζ :=
    funext (exactly _ (possible hn A hd) ζ hz)
  rw [ee]
  exact hh ζ hz

#print axioms exactly
#print axioms endpoint
end
end IndependentAdaptive
