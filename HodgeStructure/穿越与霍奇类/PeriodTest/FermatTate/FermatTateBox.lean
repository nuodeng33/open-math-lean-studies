import FermatTateSign

namespace FermatTate
noncomputable section

def tray (c : Fin 6 → Box) (t : Fin 6 → ℤ) (d : Box) : ℤ :=
  ∑ k : Fin 6, if c k = d then t k else 0

def cell (c : Fin 6 → Box) (s u v : Fin 6 → ℤ) (i : Fin 3) (j : Fin 2)
    (a b : ℤ) : ℤ :=
  tray c (fun k => (if u k = a ∧ v k = b then s k else 0) -
    (if u k = -a ∧ v k = -b then s k else 0)) (i,j)

def Rectangles (c : Fin 6 → Box) (s u v : Fin 6 → ℤ) : Prop :=
  ∀ i i' j j' a a' b b', Sign a → Sign a' → Sign b → Sign b' →
    cell c s u v i j a b - cell c s u v i j' a b' =
    cell c s u v i' j a' b - cell c s u v i' j' a' b'

def column (c : Fin 6 → Box) (s v : Fin 6 → ℤ) (j : Fin 2) : ℤ :=
  ∑ i : Fin 3, tray c (fun k => s k * v k) (i,j)

theorem cell_differences (c : Fin 6 → Box) (s u v : Fin 6 → ℤ)
    (hu : ∀ k, Sign (u k)) (hv : ∀ k, Sign (v k)) (i : Fin 3) (j : Fin 2) :
    cell c s u v i j 1 1 - cell c s u v i j (-1) 1 =
       tray c (fun k => s k * u k) (i,j) ∧
    cell c s u v i j 1 1 - cell c s u v i j 1 (-1) =
       tray c (fun k => s k * v k) (i,j) := by
  constructor <;> unfold cell tray <;> rw [← Finset.sum_sub_distrib] <;>
    apply Finset.sum_congr rfl <;> intro k _ <;> by_cases h : c k = (i,j) <;>
    rcases hu k with x | x <;> rcases hv k with y | y <;> norm_num [h,x,y]

theorem square_separation (c : Fin 6 → Box) (s u v : Fin 6 → ℤ)
    (hu : ∀ k, Sign (u k)) (hv : ∀ k, Sign (v k))
    (hr : Rectangles c s u v) :
    (∀ ij : Box, tray c (fun k => s k * u k) ij =
      tray c (fun k => s k * u k) (ij.1,0)) ∧
    (∀ ij : Box, tray c (fun k => s k * v k) ij =
      tray c (fun k => s k * v k) (0,ij.2)) := by
  have E := cell_differences c s u v hu hv
  constructor
  · rintro ⟨i,j⟩
    rw [← (E i j).1, ← (E i 0).1]
    have h := hr i i j 0 1 (-1) 1 1 (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) (Or.inl rfl)
    omega
  · rintro ⟨i,j⟩
    rw [← (E i j).2, ← (E 0 j).2]
    exact hr i 0 j j 1 1 1 (-1) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inr rfl)

theorem grid_bijective (c : Fin 6 → Box) (s v : Fin 6 → ℤ)
    (hc : ∀ ij : Box, tray c (fun k => s k * v k) ij =
      tray c (fun k => s k * v k) (0,ij.2))
    (h : ∀ j j', 6 ∣ column c s v j - column c s v j')
    (a : Fin 2) (ha : ¬ 6 ∣ column c s v a) : Function.Bijective c := by
  apply (Fintype.bijective_iff_surjective_and_card c).2
  refine ⟨?_, by decide⟩
  rintro ⟨i,j⟩
  by_contra hn
  have hz : tray c (fun k => s k * v k) (i,j) = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    exact ite_eq_right (fun e => hn ⟨k,e⟩)
  have ht : column c s v j = 0 := by
    apply Finset.sum_eq_zero
    intro l _
    exact (hc (l,j)).trans ((hc (i,j)).symm.trans hz)
  exact ha (by simpa only [ht, sub_zero] using h a j)

theorem grid_entry (c : Fin 6 → Box) (hc : Function.Bijective c)
    (f : Fin 6 → ℤ) (k : Fin 6) : tray c f (c k) = f k := by
  simp [tray, hc.1.eq_iff]

theorem four_twenty (c : Fin 6 → Box) (s u v : Fin 6 → ℤ)
    (hs : ∀ k, Sign (s k)) (hu : ∀ k, Sign (u k)) (hv : ∀ k, Sign (v k))
    (hr : Rectangles c s u v)
    (h : ∀ j j', 6 ∣ column c s v j - column c s v j')
    (h7 : 7 ∣ ∑ k, ((c k).1.val+1 : ℤ) * u k)
    (h5 : 5 ∣ ∑ k, ((c k).2.val+1 : ℤ) * v k) (j : Fin 2) :
    6 ∣ column c s v j := by
  by_contra hj
  obtain ⟨hr1,hr2⟩ := square_separation c s u v hu hv hr
  have hc := grid_bijective c s v hr2 h j hj
  let e := Equiv.ofBijective c hc
  let A := fun i => tray c (fun k => s k * u k) (i,0)
  let B := fun i => tray c (fun k => s k * v k) (0,i)
  have Ea (k : Fin 6) : A (c k).1 = u k * s k := by
    unfold A
    rw [←hr1 (c k), grid_entry c hc, mul_comm]
  have Eb (k : Fin 6) : B (c k).2 = v k * s k := by
    unfold B
    rw [←hr2 (c k), grid_entry c hc, mul_comm]
  apply sign_grid (fun ij => s (e.symm ij)) A B (fun _ => hs _)
  · intro i
    obtain ⟨k,hk⟩ := hc.2 (i,0)
    have he := Ea k
    rw [hk] at he
    exact he.symm ▸ (hu k).mul (hs k)
  · intro i
    obtain ⟨k,hk⟩ := hc.2 (0,i)
    have he := Eb k
    rw [hk] at he
    exact he.symm ▸ (hv k).mul (hs k)
  · rw [← Equiv.sum_comp e]
    simp only [Equiv.symm_apply_apply]
    simpa only [show (⇑e) = c from rfl,
      fun k => ((hs k).cancel (Ea k)).symm] using h7
  · rw [← Equiv.sum_comp e]
    simp only [Equiv.symm_apply_apply]
    simpa only [show (⇑e) = c from rfl,
      fun k => ((hs k).cancel (Eb k)).symm] using h5

end
end FermatTate
