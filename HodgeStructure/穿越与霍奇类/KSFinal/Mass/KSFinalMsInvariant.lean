import KSFinalMsBudget
import KSFinalOddDetect

namespace KSFinal
noncomputable section
namespace Mass


open Standard
variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}

def rot (u : I→ℚ) (i k : I) : Matrix I I ℚ :=
  Matrix.single i k (u k)-Matrix.single k i (u i)

theorem move_weighted (i k : I) (v : ℚ) (x : Tensors I n) :
    action (Matrix.single i k v) x=v • move i k x := by
  have he : Matrix.single i k v=v • Matrix.single i k (1:ℚ) := by rw [Matrix.smul_single,
    smul_eq_mul,mul_one]
  rw [he]
  exact map_smul (linearAction x) _ _

theorem rotation_fixed (u : I→ℚ) (hu : ∀ i, u i≠0) (x : Tensors I n)
    (h : fixed u x) (i k : I) : action (rot u i k) x=0 := by
  have he : action (rot u i k) x =
      action (Matrix.single i k (u k)) x-action (Matrix.single k i (u i)) x :=
    map_sub (linearAction x) _ _
  rw [he,move_weighted,move_weighted,h i k,smul_smul,mul_left_comm,mul_inv_cancel₀ (hu k),mul_one,sub_self]

def slotOp (p : Fin n) (R : Matrix I I ℚ) : Module.End ℚ (Tensors I n) where
  toFun := inSlot p R
  map_add' x y := by
    funext t
    simp only [inSlot,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' c x := by
    funext t
    simp only [inSlot,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,RingHom.id_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

omit [DecidableEq I] in
theorem slot_fixed (p : Fin n) (R : Matrix I I ℚ) (x : Tensors I n)
    (h : action R x=0) : action R (inSlot p R x)=0 := by
  have he : action R (inSlot p R x)=slotOp p R (action R x) := by
    rw [action,action,map_sum]
    apply Finset.sum_congr rfl
    intro q _
    by_cases hq : q=p
    · subst q;rfl
    exact slot_other q p hq R R x
  rw [he,h,map_zero]

theorem vanish_pair (i k : I) (hi : i≠k) (u : I→ℚ) (hu : ∀ i, u i≠0)
    (d : ℕ) :
    ∀ (t : Index I n), occurrences t k=d →
      (occurrences t i+occurrences t k)%2=1 →
      ∀ x : Tensors I n, action (rot u i k) x=0 → x t=0 := by
  induction d with
  | zero =>
    intro t hd ho x hx
    have hk : ∀ p, t p≠k := by
      intro p hp
      have hh : 0<occurrences t k :=
        Finset.card_pos.mpr ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩⟩
      omega
    exact OddLie.zero_entry t i k (by change occurrences t i%2=1;omega) hk
      (u i) (u k) (hu _) x hx
  | succ d ih =>
    intro t hd ho x hx
    obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0<occurrences t k by omega)
    have ht : t p=k := (Finset.mem_filter.mp hp).2
    have ha := occ_update t p k i ht i
    have hb := occ_update t p k i ht k
    simp [delta,hi,hi.symm] at ha hb
    have hc := ih (Function.update t p i) (by omega) (by omega)
      (inSlot p (rot u i k) x) (slot_fixed p _ _ hx)
    rw [rot,OddLie.slot_turn p i k hi,Function.update_self,ite_eq_left rfl,
      Function.update_idem,← ht,Function.update_eq_self] at hc
    exact (mul_eq_zero.mp hc).resolve_left (hu _)

theorem support (u : I→ℚ) (hu : ∀ i, u i≠0) (x : Tensors I n)
    (h : fixed u x) (hn : n%2=1) : oddSupport x := by
  intro t ht k
  obtain ⟨i,hi⟩ := OddLie.sites_odd t hn
  change occurrences t i%2=1 at hi
  by_contra hk
  have he : i≠k := fun e => hk (e ▸ hi)
  exact ht (vanish_pair i k he u hu _ t rfl (by omega) x (rotation_fixed u hu x h i k))

theorem odd_cost (u : I→ℚ) (hu : ∀ i, u i*u i=1) (k : I)
    (x : Tensors I n) (h : fixed u x) (hn : n%2=1) (r : ℕ)
    (hr : n=Fintype.card I + 2*r) :
    floorTerm (Fintype.card I) (2*(r/Fintype.card I)+1) (r%Fintype.card I) * size x ≤
      cost u k x := by
  have hd : 0<Fintype.card I := Fintype.card_pos_iff.mpr ⟨k⟩
  apply tensor_cost u hu k x h (support u (units u hu) x h hn) _ _ (by omega) (Nat.mod_lt _ hd).le
  calc
    n = Fintype.card I + 2*(r%Fintype.card I+Fintype.card I*(r/Fintype.card I)) :=
      by rw [Nat.mod_add_div,hr]
    _ = _ := by ring

end Mass
end
end KSFinal
