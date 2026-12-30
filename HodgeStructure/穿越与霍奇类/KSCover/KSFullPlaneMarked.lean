import KSFullPlaneExtension

namespace KSPlane
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSSeed KSLocal
open KSDeck (Γ V I reg Slot input holonomy)

def marked (t : Slot) := ∀ a : Δ, ∃ p : Period, ∀ z, input t (shift a z) =
   input t z + holonomy p

theorem primary :
    marked KSDeck.first ∧ marked KSDeck.secondKey ∧
      marked KSDeck.spectatorA ∧ marked KSDeck.spectatorB :=
  ⟨fun a => ⟨a.1.1,fun _ => rfl⟩,fun a => ⟨a.1.2,fun _ => rfl⟩,
    fun a => ⟨a.2.1,fun _ => rfl⟩,fun a => ⟨a.2.2,fun _ => rfl⟩⟩

theorem marked.add {s t : Slot} (hs : marked s) (ht : marked t) : marked (s+t) := by
  intro a
  obtain ⟨x,h⟩ := hs a
  obtain ⟨y,g⟩ := ht a
  refine ⟨x+y,fun z => ?_⟩
  change input s _ + input t _ = input s z + input t z + holonomy (x+y)
  rw [h,g,map_add,add_add_add_comm]

theorem marked.sub {s t : Slot} (hs : marked s) (ht : marked t) : marked (s-t) := by
  intro a
  obtain ⟨x,h⟩ := hs a
  obtain ⟨y,g⟩ := ht a
  refine ⟨x-y,fun z => ?_⟩
  change input s _ - input t _ = input s z - input t z + holonomy (x-y)
  rw [h,g,map_sub]
  abel

structure Admissible (v : KSLocal.Chart Slot) : Prop where
  x : marked v.x
  w : marked v.w
  a : marked v.a
  b : marked v.b

theorem Admissible.y {v} (h : Admissible v) : marked v.y := (h.x.sub h.a).sub h.b
theorem Admissible.z {v} (h : Admissible v) : marked v.z := (h.w.sub h.a).add h.b
theorem Admissible.c {v} (h : Admissible v) : marked v.c := (h.x.add h.w).sub h.a
theorem Admissible.d {v} (h : Admissible v) : marked v.d := (h.x.sub h.w).sub h.b

theorem admissible (k : Fin 6) : Admissible (KSDeck.slots k) := by
  obtain ⟨r,l,s,t⟩ := primary
  fin_cases k
  · exact ⟨s,t,l.add t,r.sub t⟩
  · exact ⟨s,(r.sub s).add l,t,s.sub l⟩
  · exact ⟨s,(s.sub r).sub l,s.sub r,t⟩
  · exact ⟨s,t,s.sub r,s.sub l⟩
  · exact ⟨s,t,s.sub l,r.sub t⟩
  exact ⟨s,t,r.add t,s.sub l⟩

end
end KSPlane