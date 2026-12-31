import BinaryParts

namespace Binary
variable {I : Type} [Fintype I] {q B : ℕ} {u v : I → ℕ}

theorem paired (r : I → ℕ) (hb : 2 ≤ B) : joined q B r r := by
  classical
  let f : UnitsOf r → I → ℕ := fun x => packet 1 x.1
  have hs (i : I) : (∑ x, f x i) = r i := by
    simpa only [one_mul,f] using sum_packets r 1 i
  refine ⟨UnitsOf r,inferInstance,f,f,fun _ => ⟨fun _ => Nat.ModEq.refl _,rfl⟩,?_,hs,hs⟩
  intro j
  simp only [f,mass]
  exact hb

theorem opposite (hq : 0 < q) (h : valid q u v) (hb : 2*q ≤ B) :
    joined q B (fun i => q * excess q u v i) (fun i => q * excess q v u i) := by
  classical
  obtain ⟨e⟩ := volume_matching hq h
  refine ⟨UnitsOf (excess q u v),inferInstance,fun x => packet q x.1,
    fun x => packet q (e x).1,fun _ => packet_valid ..,?_,sum_packets _ _,?_⟩
  · intro j
    rw [mass,mass,← two_mul]
    exact hb
  · intro i
    exact (Equiv.sum_comp e (fun y => packet q y.1 i)).trans (sum_packets _ _ _)

theorem assemble (hq : 0 < q) (h : valid q u v) (hb : 2*q ≤ B) : joined q B u v := by
  let m i := min (u i) (v i)
  have H := merge (paired (q:=q) m (B:=B) (by omega)) (opposite hq h hb)
  have hu : m + (fun i => q * excess q u v i) = u :=
    funext fun i => (count_at h i).symm
  have hv : m + (fun i => q * excess q v u i) = v := by
    funext i
    rw [Pi.add_apply]
    unfold m
    rw [min_comm]
    exact (count_at (shared h) i).symm
  rwa [hu,hv] at H

theorem joined_valid (h : joined q B u v) : valid q u v := by
  obtain ⟨J,inst,x,y,h1,_,h3,h4⟩ := h
  constructor
  · intro i
    rw [← h3,← h4]
    classical
    induction (Finset.univ : Finset J) using Finset.induction_on with
    | empty => simp [Nat.ModEq]
    | @insert j t hj ht =>
      rw [Finset.sum_insert hj,Finset.sum_insert hj]
      exact ((h1 j).1 i).add ht
  · calc
      _ = ∑ i, ∑ j, x j i := Finset.sum_congr rfl fun i _ => (h3 i).symm
      _ = ∑ j, ∑ i, x j i := Finset.sum_comm
      _ = ∑ j, ∑ i, y j i := Finset.sum_congr rfl fun j _ => (h1 j).2
      _ = ∑ i, ∑ j, y j i := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun i _ => h4 i

end Binary
