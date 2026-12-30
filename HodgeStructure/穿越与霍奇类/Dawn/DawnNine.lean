import DawnFull

namespace LocalArity
open Finset
noncomputable section
variable {h : ℕ} [NeZero h]

def cluster (s : Finset ℕ) (h : ℕ) : ZMod h → ℤ :=
  fun j => if j ∈ s.image (fun i : ℕ => (i:ZMod h)) then 1 else 0

theorem cluster_short (s : Finset ℕ) (h : ℕ) : shortWord (cluster s h) := by
  intro j
  unfold cluster
  split <;> omega

theorem cluster_data {s : Finset ℕ} (hs : ∀ i ∈ s, i < h) :
    occupied (cluster s h) = s.card ∧ total (cluster s h) = s.card ∧
      torque (cluster s h) = ∑ i ∈ s, (i:ℤ) := by
  let f := fun i : ℕ => (i:ZMod h)
  have hinj : Set.InjOn f s := by
    intro i hi j hj he
    have := congrArg ZMod.val he
    rwa [show (f i).val = i from ZMod.val_natCast_of_lt (hs i hi),
        show (f j).val = j from ZMod.val_natCast_of_lt (hs j hj)] at this
  have hh : ∀ j : ZMod h, j ∈ univ.filter (fun i => cluster s h i ≠ 0) ↔ j ∈ s.image f := by
    intro j
    simp [cluster,f]
  have hc : s.image f ⊆ univ := subset_univ _
  have hv : ∀ j ∈ s.image f, cluster s h j = 1 := by
    intro j hj
    exact ite_eq_left hj
  have hz : ∀ j ∉ s.image f, cluster s h j = 0 := by
    intro j hj
    exact ite_eq_right hj
  constructor
  · unfold occupied
    rw [Finset.ext hh,card_image_of_injOn hinj]
  constructor
  · unfold total
    rw [←sum_subset hc (fun j _ hj => hz j hj),sum_congr rfl hv,sum_const,
      card_image_of_injOn hinj,nsmul_eq_mul,mul_one]
  · unfold torque
    rw [←sum_subset hc (fun j _ hj => by rw [hz j hj,zero_mul]),sum_image hinj]
    apply sum_congr rfl
    intro i hi
    rw [hv _ (mem_image_of_mem f hi),one_mul]
    simp only [f,ZMod.val_natCast_of_lt (hs i hi)]

def spots (b : Bool) : Finset ℕ := insert (if b then 11 else 8) (range 8)

theorem spots_data (b : Bool) :
    (spots b).card = 9 ∧ (∑ j ∈ spots b, (j:ℤ)) = if b then 39 else 36 := by
  cases b <;> decide

theorem spots_ok {n : ℕ} (hn : 4 ≤ n) (b : Bool) : ∀ i ∈ spots b, i < 3^n := by
  have hq : 3^4 ≤ (3:ℕ)^n := Nat.pow_le_pow_right (by decide) hn
  intro i hi
  simp only [spots,mem_insert,mem_range] at hi
  split at hi <;> omega

end
end LocalArity
