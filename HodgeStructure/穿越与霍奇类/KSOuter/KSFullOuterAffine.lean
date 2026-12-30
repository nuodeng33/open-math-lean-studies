import KSFullOuterSupport

namespace KSOuter.Shape
open Finset KSSeed
open scoped Matrix
noncomputable section

variable {I B : Type*} [Fintype B] [DecidableEq B] (S : Shape I B)

def factors (m : I → LatticeMap) (v : I → Pair) (b : I → Bool) (i : I) : Slot B :=
  slot (S.chart.rows (S.label i)) (m i) (v i) (b i)

def reduced (i : I) (j : B) : ℤ := if S.label i = j then S.chart.n else 0

def reduceDual : DualRows S.reduced where
  columns i j := if S.label i=j then 1 else 0
  scales _ := S.chart.n
  positive _ := S.chart.hn
  diag i := by simp [coeff,reduced,mul_ite]
  off i j h := by simp [coeff,reduced,mul_ite,S.label.injective.ne h]

def changedOffset (t : Ambient B) (v : I → Pair) (i : I) :=
  applyRows S.chart.rows t (S.label i)+v i

def transported (t : Ambient B) (m : I → LatticeMap) (v : I → Pair)
    (b : I → Bool) (i : I) :=
  slot (S.reduced i) (m i) (S.changedOffset t v i) (b i)

theorem reads (i : I) (x : Ambient B) :
    line (S.reduced i) x = (S.chart.n:ℂ) • x (S.label i) := by
  simp [lineApply,reduced,ite_smul]

theorem shifts (i : I) (a : Lattice B) :
    act (S.reduced i) a = S.chart.n • a (S.label i) := by
  simp [act,reduced,ite_smul]

theorem atParameter (i : I) (x t : Ambient B) (m : I → LatticeMap)
    (v : I → Pair) (b : I → Bool) :
    (S.factors m v b i).value (S.parameter t x) =
      (S.transported t m v b i).value x := by
  change applyRows S.chart.rows (S.parameter t x) (S.label i)+v i =
    line (S.reduced i) x + S.changedOffset t v i
  rw [S.labelValue,S.reads,changedOffset]
  abel

theorem atPeriod (i : I) (a : Lattice B) (t : Ambient B)
    (m : I → LatticeMap) (v : I → Pair) (b : I → Bool) :
    (S.factors m v b i).row (S.shifted a) =
      (S.transported t m v b i).row a := by
  change latticeRows S.chart.rows (S.shifted a) (S.label i) = act (S.reduced i) a
  rw [S.labelShift,S.shifts]

variable [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem matchesAt (a : Lattice B) (x t : Ambient B)
    (m : I → LatticeMap) (v : I → Pair) (b : I → Bool) :
    transition (S.factors m v b) (S.shifted a) (S.parameter t x) =
      transition (S.transported t m v b) a x := by
  have q (i : I) : (S.factors m v b i).transport (S.shifted a) (S.parameter t x) =
      (S.transported t m v b i).transport a x := by
    rw [Slot.transport,Slot.transport,S.atPeriod _ _ t,S.atParameter]
    rfl
  simp only [transition,q]

structure GeometricEnd (t : Ambient B) (m : I → LatticeMap)
    (v : I → Pair) (b : I → Bool) (H : AddSubgroup (Lattice B))
    (φ : Lattice B → Ambient B → ℂ) (G : Ambient B → Tensor I) : Prop where
  localRegular : ∀ i j, Differentiable ℂ (fun x => G (S.parameter t x) i j)
  unit : ∀ a, a ∈ H → S.admissible a → ∀ z, S.onSupport t z → φ a z ≠ 0
  relation : ∀ a, a ∈ H → S.admissible a → ∀ z, S.onSupport t z →
    G (z+embed a)*(φ a z • transition (S.factors m v b) a z) =
      (φ a z • transition (S.factors m v b) a z)*G z

def property : Prop :=
  ∀ (t : Ambient B) (m : I → LatticeMap) (v : I → Pair) (b : I → Bool)
    (H : AddSubgroup (Lattice B)) [Finite (Lattice B ⧸ H)]
    (φ : Lattice B → Ambient B → ℂ) (G : Ambient B → Tensor I),
    S.GeometricEnd t m v b H φ G → ∃ c : ℂ, ∀ z, S.onSupport t z → G z = c • (1:Tensor I)

theorem affineSimple : S.property := by
  intro t m v b H _ φ G e
  obtain ⟨k,hk,q⟩ := repeated H
  have k0 : Commutes (S.transported t m v b) k (G ∘ S.parameter t) := by
    refine ⟨e.localRegular,?_⟩
    intro a x
    have p : S.shifted (k • a) ∈ H := by rw [S.multiplyShift];exact q _
    have z := e.relation _ p (S.inLattice _) _ (S.inSupport t x)
    rw [mul_smul_comm,smul_mul_assoc] at z
    have z' := smul_right_injective _ (e.unit _ p (S.inLattice _) _ (S.inSupport t x)) z
    rw [S.matchesAt,←S.atShift] at z'
    exact z'
  obtain ⟨c,hc⟩ := k0.oneScalar (rowSplit _ S.reduceDual m (S.changedOffset t v) b) hk
  refine ⟨c,fun z hz => ?_⟩
  obtain ⟨x,rfl⟩ := S.allSupport hz
  exact hc x

end
end KSOuter.Shape