import TermLevelHeights
import Mathlib.Data.Finset.Max

namespace TermLevel
variable {I J : Type*} [Fintype I] [Fintype J]

omit [Fintype I] [Fintype J] in
theorem extreme (a : I → J → ℤ) (z : ℤ) {u v : ℕ}
    (hi : ∃ i j, a i j = (u:ℤ)) (lo : ∃ i j, a i j = -(v:ℤ))
    (w : ∀ i j, -(v:ℤ) ≤ a i j ∧ a i j ≤ u) :
    IsGreatest (Set.range (fun x : I × J => |z+2*a x.1 x.2|))
      ((u:ℤ)+v+|z+u-v|) := by
  rw [←joint]
  obtain ⟨i,j,g⟩ := hi
  obtain ⟨r,s,e⟩ := lo
  constructor
  · rcases le_total |z-2*v| |z+2*u| with y|y
    · exact ⟨(i,j),by rw [max_eq_right y];simp [g]⟩
    · exact ⟨(r,s),by rw [max_eq_left y];simp [e,sub_eq_add_neg]⟩
  · rintro _ ⟨⟨b,c⟩,rfl⟩
    have t := w b c
    simp only [abs_eq_max_neg]
    omega

theorem attained (a : I → J → ℤ) (z : ℤ) {t : ℕ}
    (h : (∑ i, ∑ j, (a i j).natAbs) ≤ t) (lt : t < Fintype.card I * Fintype.card J) :
    ∃ u v : ℕ, IsGreatest (Set.range (fun x : I × J => |z+2*a x.1 x.2|))
       ((u:ℤ)+v+|z+u-v|) ∧
       (∀ k, (∑ i, pos a k i) ≤ t ∧ (∑ i, pos (fun i j => -a i j) k i) ≤ t) ∧
       (∀ i j, -(v:ℤ) ≤ a i j ∧ a i j ≤ (u:ℤ)) ∧
       (∃ i j, a i j = (u:ℤ)) ∧ (∃ i j, a i j = -(v:ℤ)) := by
  obtain ⟨i,j,y⟩ := hasEnds a (h.trans_lt lt)
  have g : (Finset.univ : Finset (I × J)).Nonempty := ⟨(i,j),Finset.mem_univ _⟩
  obtain ⟨⟨b,c⟩,_,hi⟩ := Finset.exists_max_image _ (fun x => a x.1 x.2) g
  obtain ⟨⟨r,s⟩,_,lo⟩ := Finset.exists_min_image _ (fun x => a x.1 x.2) g
  have w (x : I) (p : J) : a r s ≤ a x p ∧ a x p ≤ a b c :=
    ⟨lo (x,p) (Finset.mem_univ _),hi (x,p) (Finset.mem_univ _)⟩
  have n := w i j
  let u := (a b c).toNat
  let v := (-a r s).toNat
  have w' (x : I) (p : J) : -(v:ℤ) ≤ a x p ∧ a x p ≤ u := by
    have f := w x p
    unfold v u
    omega
  have hu : ∃ x p, a x p = (u:ℤ) := ⟨b,c,by unfold u; omega⟩
  have hv : ∃ x p, a x p = -(v:ℤ) := ⟨r,s,by unfold v; omega⟩
  exact ⟨u,v,extreme a z hu hv w',enough a h,w',hu,hv⟩

end TermLevel
