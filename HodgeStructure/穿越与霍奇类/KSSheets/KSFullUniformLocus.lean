import KSFullUniformParameters

namespace KSUniform
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSGerm (V I goodAt)
variable {J : Type}

open KSSeed (Period displacement displacementInjective)
open KSDeck (Γ)
variable (p : V) (b : Bool)

def labels : Set Period := onSheet p b id
def singlePair := pair (J:=Period) p b id

theorem labelUnique {m n : Period} (h : m ∈ labels p b) (k : n ∈ labels p b) :
    m=n :=
  displacementInjective ((show KSSingle.coords b p = displacement m from h).symm.trans k)

theorem atMostOne {m n : Γ} (h : m ∈ both p) (k : n ∈ both p) : m=n :=
  Prod.ext (labelUnique p false h.1 k.1) (labelUnique p true h.2 k.2)

theorem labelsFinite : (labels p b).Finite :=
  Set.Subsingleton.finite (fun _ h _ k => labelUnique p b h k)

theorem bothFinite : (both p).Finite :=
  Set.Subsingleton.finite (fun _ h _ k => atMostOne p h k)

theorem singleIf {m : Period} (h : m ∈ labels p b) : labels p b = {m} := by
  ext j
  exact ⟨fun q => labelUnique p b q h,fun a => (Set.mem_singleton_iff.mp a).symm ▸ h⟩

theorem bothIf {m : Γ} (h : m ∈ both p) : both p = {m} := by
  ext j
  exact ⟨fun q => atMostOne p q h,fun a => (Set.mem_singleton_iff.mp a).symm ▸ h⟩

theorem lifting {m : Period} :
    m ∈ labels p b ↔ KSReframe.normal b (KSSheet.clear b m p) :=
  (KSSheet.atSupport _ _ _).symm

theorem onto (k : Fin 6) : (labels p b).Nonempty ↔ KSReframe.simple k b (KSDeck.planeMap k p) := by
  rw [KSSheet.singles]
  constructor
  · rintro ⟨m,h⟩
    exact ⟨m,(lifting p b).mp h,fun _ y => labelUnique _ _ ((lifting _ _).mpr y) h⟩
  rintro ⟨m,h,_⟩
  exact ⟨m,(lifting p b).mpr h⟩

theorem pairing {m : Γ} :
    m ∈ both p ↔ m.1 ∈ labels p false ∧ m.2 ∈ labels p true := Iff.rfl

theorem normalized {m : Γ} (h : m ∈ both p) :
    (proj m (f p).1,proj m (f p).2) = KSGerm.f ∧
    (proj m (g p).1,proj m (g p).2) = KSGerm.g :=
  ⟨normal _ false _ h.1,normal _ true _ h.2⟩

end
end KSUniform