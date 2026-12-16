import ParityOpening

/-! §3 at the exact v1 parameters. Fixed-in-step excess margin below
    the top cost; open set in four *physical* coordinates. -/
noncomputable section
namespace MAIS.CoinLine.Parity.Original
open Mixed Plane Filter Real MeasureTheory
open scoped Topology

theorem physical_opening {α δ : ℝ} (hα : 0 < α) (hδ : δ < 1) (hu : ∀ k, extendsAt δ k)
    {R : ℝ} {z : Row} (hz : z ∈ opening α δ R) :
    unpack.symm z ∈ plus (α^2) ∧
      ∀ n : ℕ, unpack.symm z ∈ hit (α^2) (2*n) ∧ unpack.symm z ∉ hit (α^2) (2*n+1) := by
  have hh : Ready α δ (unpack.symm z) :=
    ⟨decode α z,false,decode_inv hα hz.1,rfl,hz.2.2.1,fun a ha => (hz.2.2.2.1 a ha).le⟩
  exact ⟨patch_plus hα hδ hu hh,all_steps hα hδ hu hh⟩

theorem positive_patch :
    ∀ᶠ η : ℝ in 𝓝 0, 0 < η →
      tRay η C0 < lowerCost η ∧ lowerCost η < topCost η ∧ topCost η < 47/η ∧
      ∀ R : ℝ, 0 < R → ∃ A : Set Row, IsOpen A ∧ 0 < volume A ∧ ∀ z ∈ A,
        0 < z.1 ∧ z.1 < R ∧ energy z < lowerCost η ∧ unpack.symm z ∈ plus η ∧
          ∀ n : ℕ, unpack.symm z ∈ hit η (2*n) ∧ unpack.symm z ∉ hit η (2*n+1) := by
  obtain ⟨δ,hd,hd',hu⟩ := uniform_pair
  have hh : Continuous (fun η : ℝ => (√η)^4) := by fun_prop
  have hd0 : (√(0:ℝ))^4 < δ := by simpa using hd
  filter_upwards [hh.continuousAt.eventually (gt_mem_nhds hd0)] with η he
  intro hη
  obtain ⟨h1,h2,h3⟩ := cost_room hη
  refine ⟨h1,h2,h3,fun R hR => ?_⟩
  let α := √η
  have ha : 0 < α := sqrt_pos_of_pos hη
  have hop := opening_open ha δ R
  refine ⟨opening α δ R,hop,hop.measure_pos volume (opening_nonempty ha he hR),?_⟩
  intro z hz
  rw [← show α^2 = η from sq_sqrt hη.le]
  exact ⟨hz.1,hz.2.1,hz.2.2.2.2,physical_opening ha hd' hu hz⟩

end MAIS.CoinLine.Parity.Original
