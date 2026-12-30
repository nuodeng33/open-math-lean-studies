import KSFullCovNatural

namespace KSCov
open KSLocal KSKoszul
open scoped Matrix Kronecker Manifold ContDiff
noncomputable section

open KSSeed KSGerm KSHol Filter Topology

def maps (j : Bool) (u : Choices) (v : Keys) :=
  (constrained (KSSeed.before j) u v).read

theorem coherence (j : Bool) (u : Choices) (v : Keys) :
    maps j u v * maps j u (-v) = 1 := by
  rw [maps,maps,reads,reads,Reflection.coherence]

def inFrame (j : Bool) (u : Choices) : Reflection Keys (Fin 2) R :=
  ⟨maps j u,coherence j u⟩

theorem given (j : Bool) (u : Choices) :
    inFrame j u = replace (KSHol.source j) (charts (KSSeed.before j) u) := by
  have h : maps j u = (replace (KSHol.source j) (charts (KSSeed.before j) u)).θ :=
    funext fun v => reads _ _ _
  exact (Reflection.mk.injEq _ _ _ _).mpr h

def gauges (j : Bool) := charts (KSSeed.before j)

theorem outputs (j : Bool) (a b : Surface) :
  let s := spectatorA a
  let t := spectatorB b
  (∀ i k : Bool,
    let w := (KSLocal.Chart.transverse (Reflection.which i k)).symm ⟨0,0,s,t⟩
    realized (KSGerm.domain.mixed (Fin 2)) (fun u => middle (gauges j u) w i k)
      (fun u => (inFrame j u).via w false i k)
      (fun u => (inFrame j u).via w true i k)) ∧
  (∀ p : Bool,
    let w := (KSLocal.Chart.transverse 4).symm ⟨0,0,s,t⟩
    realized (KSGerm.domain.source (Fin 2)) (fun u => full (gauges j u) w p)
      (fun u => (inFrame j u).source w p false)
      (fun u => (inFrame j u).source w p true)) ∧
  (∀ p : Bool,
    let w := (KSLocal.Chart.transverse 5).symm ⟨0,0,s,t⟩
    realized (KSGerm.domain.target (Fin 2)) (fun u => target (gauges j u) w p)
      (fun u => (inFrame j u).target w p false)
      (fun u => (inFrame j u).target w p true)) := by
  simp only [given]
  exact allLifts (KSHol.source j) (gauges j) 0 (spectatorA a) (spectatorB b)

theorem verified (j : Bool) (a b : Surface) :
    (∀ (u : Choices) (v : Keys), ∀ᶠ z in 𝓝 (0:V),
      op ((constrained (KSSeed.before j) u v).fn z) =
        adapted (KSSeed.before j) (u (-v)).val (u v).val (v.val z)) ∧
    (∀ i k : Bool,
      let w := (KSLocal.Chart.transverse (Reflection.which i k)).symm
        ⟨0,0,spectatorA a,spectatorB b⟩
      realized (KSGerm.domain.mixed (Fin 2)) (fun u => middle (gauges j u) w i k)
        (fun u => (inFrame j u).via w false i k)
        (fun u => (inFrame j u).via w true i k)) ∧
    (∀ p : Bool,
      let w := (KSLocal.Chart.transverse 4).symm ⟨0,0,spectatorA a,spectatorB b⟩
      realized (KSGerm.domain.source (Fin 2)) (fun u => full (gauges j u) w p)
        (fun u => (inFrame j u).source w p false)
        (fun u => (inFrame j u).source w p true)) ∧
    (∀ p : Bool,
      let w := (KSLocal.Chart.transverse 5).symm ⟨0,0,spectatorA a,spectatorB b⟩
      realized (KSGerm.domain.target (Fin 2)) (fun u => target (gauges j u) w p)
        (fun u => (inFrame j u).target w p false)
        (fun u => (inFrame j u).target w p true)) :=
  ⟨actualGerm _,outputs j a b⟩

end
end KSCov