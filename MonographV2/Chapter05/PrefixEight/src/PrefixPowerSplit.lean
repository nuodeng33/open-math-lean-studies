import PrefixPower

namespace MF25.PrefixFreedom.Screen

private theorem power_column_mono (K a i : Nat) (f g : Nat → Nat → Nat → Bool)
    (h : ∀ a b t, f a b t = true → g a b t = true) (ds : List Nat) :
    column K a i f ds = true → column K a i g ds = true := by
  induction ds generalizing i with
  | nil => exact id
  | cons b ds ih =>
    simp only [column]
    split
    · exact id
    simp only [Bool.and_eq_true]
    exact fun H => ⟨h _ _ _ H.1,ih _ H.2⟩

private theorem power_pairs_mono (K i : Nat) (f g : Nat → Nat → Nat → Bool)
    (h : ∀ a b t, f a b t = true → g a b t = true) (ds : List Nat) :
    pairs K i f ds = true → pairs K i g ds = true := by
  induction ds generalizing i with
  | nil => exact id
  | cons a ds ih =>
    simp only [pairs]
    split
    · exact id
    simp only [Bool.and_eq_true]
    exact fun H => ⟨power_column_mono K a _ f g h _ H.1,ih _ H.2⟩

private theorem power_repeated_mono (s : Node) (k K a b t lo : Nat) (f g : Nat → Nat → Bool)
    (h : ∀ z c, f z c = true → g z c = true) (n : Nat) :
    repeated s k K a b t lo f n = true → repeated s k K a b t lo g n = true := by
  induction n with
  | zero => exact id
  | succ n ih =>
    simp only [repeated]
    split
    · exact id
    split
    · exact ih
    split
    · exact id
    split
    · exact id
    simp only [Bool.and_eq_true]
    exact fun H => ⟨h _ _ H.1,ih H.2⟩

theorem power_walk_mono (s : Node) (k K lo hi : Nat) (f g : Nat → Nat → Nat → Nat → Bool)
    (h : ∀ a b z c, f a b z c = true → g a b z c = true) :
    walk s k K lo hi f = true → walk s k K lo hi g = true := by
  unfold walk
  apply power_pairs_mono
  intro a b t
  dsimp only
  split
  · exact id
  split
  · exact power_repeated_mono s k K a b t lo (f a b) (g a b) (h a b) _
  split
  · exact id
  split <;> split <;> first | exact id | exact h a b _ _

theorem power_phase_mono (m L h k : Nat) (s : Node) (f g : Node → Bool)
    (ok : ∀ t, f t = true → g t = true) :
    phase m L h k s false f = true → phase m L h k s false g = true := by
  simp only [phase,Bool.false_eq_true,ite_false]
  split
  · exact id
  apply power_walk_mono
  exact fun _ _ _ _ => ok _

private theorem power_same_sound {s t : Node} (h : same s t = true) : s = t := by
  rcases s with ⟨d,e,f,⟨a,b,c⟩,⟨x,y,z⟩⟩
  rcases t with ⟨d',e',f',⟨a',b',c'⟩,⟨x',y',z'⟩⟩
  simp only [same,Bool.and_eq_true,beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩
  rfl

def PowerAccepted (m L h n : Nat) (xs : List Node) : Prop :=
  ∀ s ∈ xs, powered m L h n s = true

def coverStep (m L h n : Nat) (s : Node) (kids : List Node) : Bool :=
  phase m L h (m-(n+1)) s false fun t =>
    if gateOK s t.one.head t.one.pivot && windowOK m L (m-n) t.loss (t.ds.headD 0)
    then present kids t else true

variable {m L h n : Nat} {s : Node} {xs : List Node}

theorem powerNil : PowerAccepted m L h n [] := by
  intro t ht
  contradiction

theorem powerCons (head : powered m L h n s = true) (tail : PowerAccepted m L h n xs) :
    PowerAccepted m L h n (s::xs) := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl|ht
  · exact head
  exact tail t ht

theorem powerSplit (kids : List Node) (hn : 0 < n)
    (cover : coverStep m L h n s kids = true)
    (ok : PowerAccepted m L h n kids) : powered m L h (n+1) s = true := by
  rw [powered]
  dsimp only
  split
  · rw [ite_eq_right (by simp;omega : ¬(n == 0) = true)]
    unfold coverStep at cover
    refine power_phase_mono m L h _ s _ _ ?_ cover
    intro t ht
    split
    next good =>
      by_cases hw : windowOK m L (m-n) t.loss (t.ds.headD 0) = true
      · rw [ite_eq_left (by rw [good,hw]; rfl)] at ht
        obtain ⟨u,hu,he⟩ := List.any_eq_true.mp ht
        exact power_same_sound he ▸ ok u hu
      · cases n with
        | zero => omega
        | succ n =>
          rw [powered]
          dsimp only
          rw [ite_eq_right hw]
    · rfl
  · rfl

end MF25.PrefixFreedom.Screen
