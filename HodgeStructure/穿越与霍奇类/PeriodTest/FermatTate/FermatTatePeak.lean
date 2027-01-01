import FermatTateSignal

namespace FermatTate
noncomputable section

def Bounded (x : ℤ) : Prop := -1 ≤ x ∧ x ≤ 1

theorem six_bounds (x : Fin 6 → ℤ) (h : ∀ k, Bounded (x k)) :
    -6 ≤ ∑ k, x k ∧ (∑ k, x k) ≤ 6 := by
  have a := Finset.sum_le_sum (s := Finset.univ) (fun k _ => (h k).1)
  have b := Finset.sum_le_sum (s := Finset.univ) (fun k _ => (h k).2)
  norm_num at a b
  exact ⟨a,b⟩

theorem six_peak (x : Fin 6 → ℤ) (h : ∀ k, Bounded (x k))
    (top : 6 ∣ ∑ k, x k) (hn : ∑ k, x k ≠ 0) :
    ∀ k, x k = x 0 ∧ Sign (x k) := by
  obtain ⟨a,b⟩ := six_bounds x h
  have E : (∑ k, x k) = 6 ∨ (∑ k, x k) = -6 := by omega
  intro k
  rcases E with e | e
  · have eq := (Finset.sum_eq_sum_iff_of_le (s:=Finset.univ)
      (fun i _ => (h i).2)).mp (by simpa using e)
    exact ⟨(eq k (Finset.mem_univ _)).trans (eq 0 (Finset.mem_univ _)).symm,
      Or.inl (eq k (Finset.mem_univ _))⟩
  · have eq := (Finset.sum_eq_sum_iff_of_le (s:=Finset.univ)
      (fun i _ => (h i).1)).mp (by simpa using e.symm)
    exact ⟨(eq k (Finset.mem_univ _)).symm.trans (eq 0 (Finset.mem_univ _)),
      Or.inr (eq k (Finset.mem_univ _)).symm⟩

def double5 : Fin 4 → Fin 4 := ![1,3,0,2]
def negate5 : Fin 4 → Fin 4 := ![3,2,1,0]

def delta5 (a v : Fin 4) : ℤ := if v = a then 1 else 0

def diff5 (a v : Fin 4) : ℤ := delta5 a v - delta5 (negate5 a) v

def transfer5 (e : Bool) (a v : Fin 4) : ℤ :=
  if e then
    ((diff5 a v - diff5 (double5 a) v) -
        (diff5 (negate5 (double5 a)) v - diff5 a v)) / 2
  else diff5 (double5 a) v - diff5 a v

theorem transfer5_bounded (e : Bool) (a v : Fin 4) : Bounded (transfer5 e a v) := by
  revert e a v
  unfold Bounded
  decide

theorem transfer5_faithful (e f : Bool) (a b : Fin 4)
    (he : ∀ v, transfer5 e a v = transfer5 f b v) : a = b := by
  revert he
  revert e f a b
  decide

theorem six_by_five (a : Fin 6 → Fin 4) (e : Fin 6 → Bool)
    (hz : 5 ∣ ∑ k, (((a k).val:ℤ) + 1))
    (hi : ∀ v w, 12 ∣ (∑ k, transfer5 (e k) (a k) v) -
                       ∑ k, transfer5 (e k) (a k) w)
    (hne : ∃ v w, (∑ k, transfer5 (e k) (a k) v) ≠
                       ∑ k, transfer5 (e k) (a k) w) : False := by
  obtain ⟨v,w,hv⟩ := hne
  let t := fun u k => transfer5 (e k) (a k) u
  let T := fun u => ∑ k, t u k
  have h (u) : -6 ≤ T u ∧ T u ≤ 6 :=
    six_bounds (t u) (fun _ => transfer5_bounded _ _ _)
  have pk (u) : T u = 6 ∨ T u = -6 := by
    change T v ≠ T w at hv
    have h1 : 12 ∣ T v - T w := hi _ _
    have h2 : 12 ∣ T v - T u := hi _ _
    have h3 := h v
    have h4 := h w
    have h5 := h u
    omega
  have hs (u k) : t u k = t u 0 := by
    have h1 := pk u
    unfold T at h1
    exact (six_peak (t u) (fun _ => transfer5_bounded _ _ _)
      (by omega) (by omega) k).1
  have eq (k) := transfer5_faithful (e k) (e 0) (a k) (a 0) (fun u => hs u k)
  have he : (∑ k, (((a k).val:ℤ)+1)) = ∑ _ : Fin 6, (((a 0).val:ℤ)+1) :=
    Finset.sum_congr rfl (fun k _ => by rw [eq k])
  rw [he] at hz
  norm_num at hz
  omega

end
end FermatTate
