import CompetitionEndpoint
namespace MF25.ChapterSix.HistoryJets
open Polynomial Set MF25.ChapterSix.Quartic Filter Metric
open scoped Topology
noncomputable section

abbrev Pt := ℝ × ℝ
def normal (u : Pt) : Pt →L[ℝ] ℝ :=
  u.1 • ContinuousLinearMap.snd ℝ ℝ ℝ - u.2 • ContinuousLinearMap.fst ℝ ℝ ℝ
theorem normal_fiber {u p q : Pt} (hu : ‖u‖=1) (he : normal u q = normal u p) :
    ∃ t : ℝ, q = p+t • u := by
  rcases u with ⟨u,v⟩
  rcases p with ⟨a,b⟩
  rcases q with ⟨c,d⟩
  change u*d - v*c = u*b - v*a at he
  by_cases h : u = 0
  · subst u
    have hv : v ≠ 0 := by
      intro h
      subst v
      change ‖(0:Pt)‖ = 1 at hu
      simp at hu
    have hc : c = a := (mul_right_injective₀ hv) (by linarith only [he] : v*c=v*a)
    refine ⟨(d-b)/v, Prod.ext ?_ ?_⟩
    · change c = a+ _*0
      simpa using hc
    · change d = b+(d-b)/v*v
      field_simp
      ring
  · refine ⟨(c-a)/u,Prod.ext ?_ ?_⟩
    · change c = a+(c-a)/u*u
      field_simp
      ring
    · change d = b+(c-a)/u*v
      field_simp
      linarith only [he]

abbrev Upper := Fin 50 → ℝ
def baseAt (h : Upper) (b : ℝ) : Base := WithLp.toLp 2 fun i : Fin 51 =>
  if hi : i.val < 50 then h ⟨i.val,hi⟩ else b
def atPlane (h : Upper) (p : Pt) : Full := pair (baseAt h p.2) p.1
def tiltSlice (h : Upper) : Set Pt := atPlane h ⁻¹' closure rawTilted
def horizSlice (h : Upper) : Set ℝ := baseAt h ⁻¹' closure horizontalBases
def jointSlice (h : Upper) : Set Pt := atPlane h ⁻¹' jointBoundary56

theorem plane_add (h : Upper) (p u : Pt) (t : ℝ) :
    atPlane h (p+t • u) = atPlane h p + rise (t • u) := by
  have hb : baseAt h (p.2+t*u.2) = baseAt h p.2 + (t*u.2) • eB := by
    apply PiLp.ext; intro i
    change (if hi : i.val<50 then h ⟨i.val,hi⟩ else p.2+t*u.2) =
      (if hi : i.val<50 then h ⟨i.val,hi⟩ else p.2) + (t*u.2)*(if i.val=50 then 1 else 0)
    by_cases hi : i.val<50
    · have hn : i.val ≠ 50 := by omega
      simp [hi,hn]
    · have he : i.val=50 := by omega
      simp [he]
  exact congrArg (fun a => pair a (p.1+t*u.1)) hb

theorem slice_lines {h : Upper} {p : Pt} (hp : p ∈ tiltSlice h) :
    ∃ u : Pt, ‖u‖=1 ∧ ∀ t : ℝ, p+t • u ∈ tiltSlice h := by
  obtain ⟨u,hu,hl⟩ := tilted_closed_lines _ hp
  refine ⟨u,hu,?_⟩
  intro t
  change atPlane h (p+t • u) ∈ closure rawTilted
  rw [plane_add]; exact hl t

def Family (h : Upper) := {p : Pt × Pt //
  p.1 ∈ tiltSlice h ∧ ‖p.2‖=1 ∧ ∀ t : ℝ, p.1+t • p.2 ∈ tiltSlice h}
def normalAt {h : Upper} (s : Family h) : Pt →L[ℝ] ℝ := normal s.val.2
def levelAt {h : Upper} (s : Family h) : ℝ := normalAt s s.val.1

theorem tilted_complement (h : Upper) : (tiltSlice h)ᶜ =
    outside (normalAt (h:=h)) levelAt := by
  ext q
  constructor
  · intro hq s he
    have hmem := s.property
    obtain ⟨t,rfl⟩ := normal_fiber hmem.2.1 he
    exact hq (hmem.2.2 t)
  · intro hq hmem
    obtain ⟨u,hu,hl⟩ := slice_lines hmem
    exact hq ⟨(q,u),hmem,hu,hl⟩ rfl

theorem joint_complement (h : Upper) : (jointSlice h)ᶜ =
    (tiltSlice h)ᶜ ∩ Prod.snd ⁻¹' (horizSlice h)ᶜ := by
  ext z
  change (¬ atPlane h z ∈ jointBoundary56) ↔ ((¬ atPlane h z ∈ closure rawTilted) ∧ (¬ baseAt h z.2 ∈ closure horizontalBases))
  rw [jointBoundary56,closure_union,horizontal_closed_image,mem_union]
  change (¬(baseAt h z.2 ∈ closure horizontalBases ∨ atPlane h z ∈ closure rawTilted)) ↔ _
  tauto

theorem normalized_degree56_missing_component (h : Upper) (q : Pt) (hq : q ∈ (jointSlice h)ᶜ) :
    connectedComponentIn (jointSlice h)ᶜ q = connectedComponentIn (tiltSlice h)ᶜ q ∩
      Prod.snd ⁻¹' connectedComponentIn (horizSlice h)ᶜ q.2 := by
  rw [joint_complement, tilted_complement] at hq ⊢
  exact missing_component _ _ _ _ hq
theorem normalized_degree56_tilt_chamber (h : Upper) (q : Pt) :
    Convex ℝ (connectedComponentIn (tiltSlice h)ᶜ q) := by
  rw [tilted_complement]
  exact chamber_convex _ _ _
#print axioms normalized_degree56_missing_component
#print axioms normalized_degree56_tilt_chamber

end
end MF25.ChapterSix.HistoryJets
