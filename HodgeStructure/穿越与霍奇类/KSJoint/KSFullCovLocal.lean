import KSFullCovDescent

namespace KSCov
open KSLocal KSKoszul
open scoped Matrix Kronecker Manifold ContDiff
noncomputable section

variable {T I U : Type*} [AddCommGroup T] [Fintype I] [DecidableEq I] [Nonempty U]
    (L : Reflection T I KSGerm.R) (G : U → T → Change I KSGerm.R)
    (v : KSLocal.Chart T) (k : I)

include k in
theorem mixedClass (i j : Bool) (h : v.meets (Reflection.which i j)) :
    realized (KSGerm.domain.mixed I) (fun u => middle (G u) v i j)
      (fun u => (replace L (G u)).via v false i j)
      (fun u => (replace L (G u)).via v true i j) := by
  obtain ⟨a,b⟩ := KSGerm.crossing L v k i j h
  exact classOf _ _ _ _ _ _ a b (fun u => via L (G u) v false i j h)
    (fun u => via L (G u) v true i j h)

include k in
theorem firstClass (p : Bool) (h : v.meets 4) :
    realized (KSGerm.domain.source I) (fun u => full (G u) v p)
      (fun u => (replace L (G u)).source v p false)
      (fun u => (replace L (G u)).source v p true) := by
  obtain ⟨a,b⟩ := KSGerm.fromSource L v k h p
  exact classOf _ _ _ _ _ _ a b (fun u => source L (G u) v p false h)
    (fun u => source L (G u) v p true h)

include k in
theorem finalClass (p : Bool) (h : v.meets 5) :
    realized (KSGerm.domain.target I) (fun u => target (G u) v p)
      (fun u => (replace L (G u)).target v p false)
      (fun u => (replace L (G u)).target v p true) := by
  obtain ⟨a,b⟩ := KSGerm.atTarget L v k h p
  exact classOf _ _ _ _ _ _ a b (fun u => out L (G u) v p false h)
    (fun u => out L (G u) v p true h)

include k in
theorem allLifts (s t : T) :
  (∀ i j : Bool,
    let w := (KSLocal.Chart.transverse (Reflection.which i j)).symm ⟨0,0,s,t⟩
    realized (KSGerm.domain.mixed I) (fun u => middle (G u) w i j)
      (fun u => (replace L (G u)).via w false i j)
      (fun u => (replace L (G u)).via w true i j)) ∧
  (∀ p : Bool,
    let w := (KSLocal.Chart.transverse 4).symm ⟨0,0,s,t⟩
    realized (KSGerm.domain.source I) (fun u => full (G u) w p)
      (fun u => (replace L (G u)).source w p false)
      (fun u => (replace L (G u)).source w p true)) ∧
  (∀ p : Bool,
    let w := (KSLocal.Chart.transverse 5).symm ⟨0,0,s,t⟩
    realized (KSGerm.domain.target I) (fun u => target (G u) w p)
      (fun u => (replace L (G u)).target w p false)
      (fun u => (replace L (G u)).target w p true)) :=
  ⟨fun i j => mixedClass L G _ k i j (KSLocal.Chart.transverseCoordinates _ s t).1,
   fun p => firstClass L G _ k p (KSLocal.Chart.transverseCoordinates _ s t).1,
   fun p => finalClass L G _ k p (KSLocal.Chart.transverseCoordinates _ s t).1⟩

end
end KSCov