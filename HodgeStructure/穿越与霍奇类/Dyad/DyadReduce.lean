import DyadRows

noncomputable section
namespace Dyad
variable {G H : Type} [AddCommGroup G] [AddCommGroup H]

variable {ι : Type} [Fintype ι]
variable {x : ι → ℕ → G} {y : ι → ℕ → H} {P : Prop}

theorem align [Nonempty ι] (h : Test P x) (g : Live P y)
    {n : ℕ} {z : ι → ℤ} (e : row x n z = 0) :
    ∃ w : ι → ℤ, row x n (fun i => 2*w i) = 0 ∧
                      row y n (fun i => 2*w i) = row y n z := by
  have h0 : row x 0 z = 0 := by rw [reduceRow h.live.1 z n,e,smul_zero]
  by_cases hp : P
  · obtain ⟨j⟩ := ‹Nonempty ι›
    choose w hw using (fun i => h.kernel z h0 i j)
    have he : (fun i => 2*w i) = fun i => z i - z j := funext fun i => (hw i).symm
    exact ⟨w,by rw [he,adjustRow _ _ (h.live.2 hp n),e],
      by rw [he,adjustRow _ _ (g.2 hp n)]⟩
  · choose w hw using h.free hp z h0
    have he : (fun i => 2*w i) = z := funext fun i => (hw i).symm
    exact ⟨w,by rw [he,e],by rw [he]⟩

theorem preserve [Nonempty ι] (h : Test P x) (g : Live P y)
    {n : ℕ} {z : ι → ℤ} (e : row x n z = 0) : row y n z = 0 := by
  induction n generalizing z with
  | zero =>
    obtain ⟨w,_,hy⟩ := align h g e
    rw [←hy,baseRow g.1]
  | succ n ih =>
    obtain ⟨w,hw,hy⟩ := align h g e
    rw [twiceRow h.live.1] at hw
    rw [←hy,twiceRow g.1]
    exact ih hw

end Dyad
