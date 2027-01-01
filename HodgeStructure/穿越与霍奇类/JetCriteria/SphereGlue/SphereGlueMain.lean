import SphereGlueResidue

/-! A single exact equation and equality of ideals, retaining all nilpotents. -/
noncomputable section
namespace SphereGlue

variable {R K I : Type*} [CommRing R] [Fintype K] [Fintype I]

theorem fixed_table (f : I → K → R)
    (hp : Pairwise (fun i j => IsCoprime (rows (f i)) (rows (f j))))
    {F : K → R} (hF : ∀ i k, F k - f i k ∈ rows (f i) ^ 2) :
    ∀ w : I → R, (∀ i, w i * (1 - w i) ∈ rows (f i)) →
      ∃ (z : R) (y : K → R),
        (∑ k, F k * y k = z * (1 - z)) ∧
        (∀ i, z - w i ∈ rows (f i)) ∧
        marked F z = ⨅ i, marked (f i) (w i) := by
  classical
  have hle i := rows_le (hF i)
  choose b h1 hs using fun i => projector (hF i)
  intro w hw
  have hz := idempotent hp hle h1 hs w hw
  obtain ⟨y, hy⟩ := equation hz
  refine ⟨_, y, hy, selection hp hle h1 hs w, ?_⟩
  ext x
  rw [marked_iff hz, kernel_iff hp hle h1 hs, Ideal.mem_iInf]
  exact forall_congr' fun i => (marked_iff (hw i)).symm

theorem universal (f : I → K → R)
    (hp : Pairwise (fun i j => IsCoprime (rows (f i)) (rows (f j)))) :
    ∃ F : K → R, (∀ i k, F k - f i k ∈ rows (f i) ^ 2) ∧
      ∀ w : I → R, (∀ i, w i * (1 - w i) ∈ rows (f i)) →
        ∃ (z : R) (y : K → R),
          (∑ k, F k * y k = z * (1 - z)) ∧
          (∀ i, z - w i ∈ rows (f i)) ∧
          marked F z = ⨅ i, marked (f i) (w i) := by
  obtain ⟨F,hF⟩ := choose_table f hp
  exact ⟨F,hF,fixed_table f hp hF⟩

end SphereGlue
