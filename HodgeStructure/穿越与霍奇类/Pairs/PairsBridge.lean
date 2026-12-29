import PairsIncidence

noncomputable section
namespace RootBudget

open Topology Filter StructureCompetition SupportChoice Finset
variable {ι B : Type} [Fintype ι] [DecidableEq ι]
variable {S : B → Word ι → Prop} {r j : ℕ}

variable [TopologicalSpace B]

variable [Nonempty B] {K : Type} [Field K] [NeZero (2:K)]
variable {n m k : ℕ} {s : Polynomial K}

theorem intrinsicEven (hc : ∀ i, IsClosed {b | S b i}) (hr : 1 ≤ r)
    (hs : IsRootJet (2*m) s) (hm : 0 < m) (hu : upperData (2*m) s m k S) :
    Preserved S r 0 := by
  rw [←evenWidth hs hm hu hr]
  exact bridge hc hr

theorem intrinsicOdd (hc : ∀ i, IsClosed {b | S b i}) (hr : 1 ≤ r)
    (hs : IsRootJet (2*m+1) s) (hm : 0 < m)
    (hl : lowerData (2*m+1) s m k S) (hu : upperData (2*m+1) s m k S)
    (hk : k ≤ Fintype.card ι) :
    Preserved S r (width (2^(Fintype.card ι-k)) r) := by
  rw [←oddWidth hs hm hl hu hk hr]
  exact bridge hc hr

theorem exactAtRoot {s₀ : Polynomial K}
    (hs₀ : IsRootJet (2*m) s₀) (hs : IsRootJet (2*m+1) s) (hm : 0 < m)
    (hk : k ≤ Fintype.card ι) (hr : 1 ≤ r)
    [TopologicalSpace (Scheme K ι m k)] [Nonempty (Scheme K ι m k)]
    (he : ∀ i, IsClosed {b | box (2*m) s₀ m k ι b i})
    (ho : ∀ i, IsClosed {b | box (2*m+1) s m k ι b i}) :
    Preserved (box (2*m) s₀ m k ι) r 0 ∧
    Preserved (box (2*m+1) s m k ι) r (width (2^(Fintype.card ι-k)) r) :=
  ⟨intrinsicEven he hr hs₀ hm (actual _ _ _ _).2,
    intrinsicOdd ho hr hs hm (actual _ _ _ _).1 (actual _ _ _ _).2 hk⟩


end RootBudget
