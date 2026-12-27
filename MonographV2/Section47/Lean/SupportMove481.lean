import Cohom481
import Mathlib.Topology.Connected.Clopen

/-! Moving the image of a local group in a constant-coefficient chart. -/
namespace MultiplicationBudget.DropUnion.Twisted481
open CategoryTheory CategoryTheory.Limits Set Metric Topology Filter
open scoped Classical
noncomputable section
variable {X : Type} [TopologicalSpace X] {D : Set X} {n : ℕ}
    {M : ModuleCat.{0} ℤ} (q : relInt D n ⟶ M)

def localImage (x : X) : Submodule ℤ M :=
  if h : x ∉ D then LinearMap.range (extendAt D n x h ≫ q).hom else ⊥

def supportedMap (K : Set X) (h : D ⊆ Kᶜ) : relInt Kᶜ n ⟶ M :=
  (TopPair.singularHomologyMap
    (TopPair.ofSubsetMap (𝟙 (TopCat.of X)) (B := D) (B' := Kᶜ) (fun _ hx => h hx))
    intOp n).unop ≫ q

theorem localImage_of_iso {x : X} (hx : x ∉ D) (K : Set X) (h : D ⊆ Kᶜ)
    (j : MapsTo (𝟙 (TopCat.of X)) Kᶜ {x}ᶜ)
    (hj : IsIso (TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 _) j) intOp n)) :
    localImage q x = LinearMap.range (supportedMap q K h).hom := by
  let J := TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 _) j) intOp n
  have hs : Function.Surjective J.unop := (ModuleCat.epi_iff_surjective _).mp
    (inferInstanceAs (Epi (TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 _) j)
      intOp n).unop))
  have comp : extendAt D n x hx ≫ q = J.unop ≫ supportedMap q K h := by
    have a : MapsTo (𝟙 (TopCat.of X)) D Kᶜ := h
    have b : MapsTo (𝟙 (TopCat.of X)) D {x}ᶜ := fun _ ht => j (h ht)
    have eq := TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq a j b (Category.id_comp _)
    have m := congrArg (fun z => TopPair.singularHomologyMap z intOp n) eq
    rw [TopPair.singularHomologyMap_comp] at m
    have m' := congrArg Quiver.Hom.unop m
    rw [unop_comp] at m'
    exact (congrArg (fun z => z ≫ q) m'.symm).trans (Category.assoc _ _ _)
  rw [localImage, dite_eq_left hx, comp]
  ext y
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨J.unop v, rfl⟩
  · rintro ⟨v, rfl⟩
    obtain ⟨w, rfl⟩ := hs v
    exact ⟨w, rfl⟩

variable [T2Space X] {k : ℕ}

theorem localImage_near (hD : IsClosed D) {x : X} (hx : x ∉ D)
    (e : OpenPartialHomeomorph X (Fin k → ℝ)) (he : x ∈ e.source) :
    ∀ᶠ y in 𝓝 x, localImage q x = localImage q y := by
  have hO : IsOpen (e.target ∩ e.symm ⁻¹' Dᶜ) :=
    e.continuousOn_symm.isOpen_inter_preimage e.open_target hD.isOpen_compl
  have hox : e x ∈ e.target ∩ e.symm ⁻¹' Dᶜ :=
    ⟨e.map_source he, by simpa only [mem_preimage, e.left_inv he, mem_compl_iff] using hx⟩
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hO.mem_nhds hox)
  let B := closedBall (e x) r
  let K := e.symm '' B
  have hb : B ⊆ e.target := fun _ h => (hsub h).1
  have hc : IsCompact B := isCompact_closedBall _ _
  have hk : IsClosed K := (hc.image_of_continuousOn (e.continuousOn_symm.mono hb)).isClosed
  have hd : D ⊆ Kᶜ := by
    rintro _ hy ⟨z, hz, rfl⟩
    exact (hsub hz).2 hy
  have H (y : X) (hy : y ∈ e.source) (hyb : e y ∈ B) :
      localImage q y = LinearMap.range (supportedMap q K hd).hom := by
    have hyn : y ∉ D := fun h => hd h ⟨e y, hyb, e.left_inv hy⟩
    exact localImage_of_iso q hyn K hd _ (TauCeti.isIso_singularHomologyMap_compl_of_chart
      intOp e hy ((convex_closedBall _ _).starConvex hyb) hyb hc.isBounded hc.isClosed hk hb n)
  filter_upwards [e.open_source.mem_nhds he,
    e.continuousAt he (Metric.closedBall_mem_nhds (e x) hr)] with y hy hyb
  exact (H _ he (mem_closedBall_self hr.le)).trans (H _ hy hyb).symm

theorem localImage_across (hD : IsClosed D) {S : Set X} (hs : IsPreconnected S)
    (h : ∀ x ∈ S, x ∉ D ∧ ∃ e : OpenPartialHomeomorph X (Fin k → ℝ), x ∈ e.source)
    {x y : X} (hx : x ∈ S) (hy : y ∈ S) : localImage q x = localImage q y := by
  refine hs.induction₂ (fun u v => localImage q u = localImage q v) ?_
    (fun _ _ _ _ _ _ a b => a.trans b) (fun _ _ _ _ a => a.symm) hx hy
  intro z hz
  obtain ⟨hn, e, he⟩ := h z hz
  exact (localImage_near q hD hn e he).filter_mono nhdsWithin_le_nhds

#print axioms localImage
#print axioms supportedMap
#print axioms localImage_of_iso
#print axioms localImage_near
#print axioms localImage_across
end
end MultiplicationBudget.DropUnion.Twisted481
