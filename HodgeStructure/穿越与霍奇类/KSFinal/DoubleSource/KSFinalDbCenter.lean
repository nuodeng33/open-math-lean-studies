import KSFinalAsAbsolute

namespace KSFinal
namespace DoubleSource

open HodgeWidth UniversalSource AnySource

variable {ι κ α : Type*} {g : ι → κ} {S : Set (Vec ι)}
    {Y : Set (Vec ι)} {t : Tests α ι}

/-- All entries have the parity of the weight. -/
def Pure (x : Vec ι) := ∃ p : ℕ, ∀ i, x i % 2 = (p : ℤ) % 2

def Central (g : ι → κ) (x : Vec ι) := ∀ i j, g i = g j → x i = x j

def Rich (g : ι → κ) (Y : Set (Vec ι)) :=
  ∀ x, x ∈ cube ι → Central g x → x ∈ Y

theorem rich (S : Set (Vec ι)) (t : Tests α ι) (b : ∀ a, g (t.l a) = g (t.r a)) :
    Rich g (letters S (blocks g) t) := by
  intro x h c
  refine ⟨⟨h,?_⟩,fun a _ => c _ _ (b a)⟩
  exact (show blocks g ≤ space S (blocks g) from le_sup_right)
    (show lift x ∈ blocks g from fun i j h => by simp only [lift,c i j h])

theorem central_fit (h : Rich g Y) (n : ℕ) (x : Vec ι) (p : Fits n x) (c : Central g x) :
    Word Y n x := by
  induction n generalizing x with
  | zero => rw [zero_only p]; exact Word.nil
  | succ n ih =>
    let v : Vec ι := fun i => if 0 < x i then 1 else -1
    have hv : v ∈ cube ι := by intro i; unfold v; split <;> simp
    have cv : Central g v := by intro i j b; simp only [v,c i j b]
    have f : Fits n (x-v) := by
      intro i
      rw [Pi.sub_apply]
      have := p i
      unfold v; split <;> omega
    have q : Central g (x-v) := by
      intro i j b
      simp only [Pi.sub_apply,c i j b,cv i j b]
    have y := Word.step (h _ hv cv) (ih _ f q)
    rwa [add_sub_cancel] at y

theorem central_all [Finite ι] (h : Rich g Y) {x : Vec ι}
    (p : Pure x) (c : Central g x) : Reach Y x := by
  classical
  cases nonempty_fintype ι
  obtain ⟨a,pa⟩ := p
  let m := Finset.univ.sup fun i => (x i).natAbs
  refine ⟨a + 2*m,central_fit h _ _ ?_ c⟩
  intro i
  have b : (x i).natAbs ≤ m := Finset.le_sup
    (f := fun i => (x i).natAbs) (Finset.mem_univ i)
  have := pa i
  omega

theorem remove_center [Finite ι] (h : Rich g Y) (s : Signs Y) {x y : Vec ι}
    (p : Pure x) (r : Reach Y y) (c : Central g (x-y)) : Reach Y x := by
  obtain ⟨n,q⟩ := r
  obtain ⟨a,pa⟩ := p
  have u : Pure (x-y) := by
    refine ⟨a+n,fun i => ?_⟩
    rw [Pi.sub_apply]
    have := pa i
    have := (q.fits s i).2.2
    omega
  simpa using (central_all h u c).plus (show Reach Y y from ⟨_,q⟩)

theorem pure_twice (x : Vec ι) : Pure ((2:ℕ) • x) := by
  refine ⟨0,fun i => ?_⟩
  rw [Pi.smul_apply,nsmul_eq_mul]
  omega

end DoubleSource
end KSFinal
