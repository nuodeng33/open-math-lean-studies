import KSFullCovAnalytic

namespace KSCov
open KSLocal KSKoszul
open scoped Matrix Kronecker Manifold ContDiff
noncomputable section

open KSSeed KSGerm KSHol Filter Topology
open scoped KSSeed

abbrev Centre (v : Keys) := {x : Surface // v.val 0 ∈ (P.chart x).source}
abbrev Choices := (v : Keys) → Centre v

def standard : Choices := fun v => ⟨v.val 0,P.source _⟩

instance : Nonempty Choices := ⟨standard⟩

theorem present (v : Keys) (i : Centre v) :
    ∀ᶠ x in 𝓝 (0:V), v.val x ∈ (P.chart i.val).source :=
  (smooth v).continuousAt.eventually ((P.chart _).open_source.eventually_mem i.property)

variable (L : LatticeMap)

def change (v : Keys) (i j : Centre v) : Coeff where
  fn z := CChange L.pull i.val j.val (v.val z)
  analytic := by
    have h : v.val 0 ∈ overlap i.val j.val := ⟨i.property,j.property⟩
    have u : IsOpen (overlap i.val j.val) :=
      (P.chart _).open_source.inter (P.chart _).open_source
    exact (((L.transitionAnalytic _ _).contMDiffAt (u.mem_nhds h)).comp 0
      (smooth v)).contDiffAt

theorem cocycle {x i j k : Surface} (e : x ∈ overlap i j)
    (h : x ∈ (P.chart k).source) :
    CChange L.pull j k x * CChange L.pull i j x = CChange L.pull i k x := by
  rw [CChange,CChange,CChange,←composition e h,L.pullPlus,KSSeed.trans e,add_sub_cancel]

theorem changeLaw (v : Keys) (i j k : Centre v) :
    (change L v j k).read * (change L v i j).read = (change L v i k).read := by
  rw [←Coeff.mulRead]
  apply Coeff.same
  filter_upwards [present _ i,present _ j,present _ k] with z e f g using cocycle L ⟨e,f⟩ g

theorem self (v : Keys) (i : Centre v) : (change L v i i).read = 1 := by
  apply Coeff.trivial
  filter_upwards [present _ i] with z h
  change L.pull (shift i.val i.val (v.val z)) _ = _
  rw [KSSeed.self h,L.pullZero]

def charts (u : Choices) (v : Keys) : Change (Fin 2) R where
  A := (change L v (standard v) (u v)).read
  B := (change L v (u v) (standard v)).read
  left := by rw [changeLaw,self]
  right := by rw [changeLaw,self]

def initial (v : Keys) : Coeff := ⟨KSHol.point L v,pointAnalytic L v⟩

def constrained (u : Choices) (v : Keys) : Coeff :=
  ((change L v (standard v) (u v)).mul (initial L v)).mul
    (change L (-v) (u (-v)) (standard (-v)))

theorem reads (u : Choices) (v : Keys) :
    (constrained L u v).read = (replace (KSHol.actual L) (charts L u)).θ v := by
  rw [constrained,Coeff.mulRead,Coeff.mulRead]
  rfl

end
end KSCov