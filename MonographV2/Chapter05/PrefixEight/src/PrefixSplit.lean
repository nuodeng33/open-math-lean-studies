import PrefixCoreEval

/-!
Large four-cut calculations can be split at arbitrary internal nodes.
Each local cover is checked against every admissible edge of that node.
No order, uniqueness or completeness assumption is made on a supplied list.
-/
namespace MF25.PrefixFreedom.Screen

private theorem column_mono (K a i : Nat) (f g : Nat → Nat → Nat → Bool)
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

private theorem pairs_mono (K i : Nat) (f g : Nat → Nat → Nat → Bool)
    (h : ∀ a b t, f a b t = true → g a b t = true) (ds : List Nat) :
    pairs K i f ds = true → pairs K i g ds = true := by
  induction ds generalizing i with
  | nil => exact id
  | cons a ds ih =>
    simp only [pairs]
    split
    · exact id
    simp only [Bool.and_eq_true]
    exact fun H => ⟨column_mono K a _ f g h _ H.1,ih _ H.2⟩

private theorem repeated_mono (s : Node) (k K a b t lo : Nat) (f g : Nat → Nat → Bool)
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

private theorem walk_mono (s : Node) (k K lo hi : Nat) (f g : Nat → Nat → Nat → Nat → Bool)
    (h : ∀ a b z c, f a b z c = true → g a b z c = true) :
    walk s k K lo hi f = true → walk s k K lo hi g = true := by
  unfold walk
  apply pairs_mono
  intro a b t
  dsimp only
  split
  · exact id
  split
  · exact repeated_mono s k K a b t lo (f a b) (g a b) (h a b) _
  split
  · exact id
  split <;> split <;> first | exact id | exact h a b _ _

private theorem phase_mono (m L h k : Nat) (s : Node) (f g : Node → Bool)
    (ok : ∀ t, f t = true → g t = true) :
    phase m L h k s false f = true → phase m L h k s false g = true := by
  simp only [phase,Bool.false_eq_true,ite_false]
  split
  · exact id
  apply walk_mono
  exact fun _ _ _ _ => ok _

def same (s t : Node) : Bool :=
  s.bits == t.bits && s.loss == t.loss &&
  s.one.head == t.one.head && s.one.pivot == t.one.pivot && s.one.before == t.one.before &&
  s.two.head == t.two.head && s.two.pivot == t.two.pivot && s.two.before == t.two.before &&
  s.ds == t.ds

private theorem same_sound {s t : Node} (h : same s t = true) : s = t := by
  rcases s with ⟨d,e,f,⟨a,b,c⟩,⟨x,y,z⟩⟩
  rcases t with ⟨d',e',f',⟨a',b',c'⟩,⟨x',y',z'⟩⟩
  simp only [same,Bool.and_eq_true,beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩
  rfl

def present (xs : List Node) (s : Node) := xs.any (same s)

def Accepted (m L h n : Nat) (xs : List Node) : Prop :=
  ∀ s ∈ xs, run m L h n s = true

variable {m L h n : Nat} {s : Node} {xs : List Node}

theorem doneNil : Accepted m L h n [] := by
  intro t ht
  contradiction

theorem doneCons (head : run m L h n s = true) (tail : Accepted m L h n xs) :
    Accepted m L h n (s::xs) := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl|ht
  · exact head
  exact tail t ht

theorem splitAt (kids : List Node) (hn : 0 < n)
    (cover : phase m L h (m-(n+1)) s false (present kids) = true)
    (ok : Accepted m L h n kids) : run m L h (n+1) s = true := by
  rw [run,show (n == 0) = false by simp;omega]
  refine phase_mono m L h _ s (present kids) _ ?_ cover
  intro t ht
  obtain ⟨u,hu,he⟩ := List.any_eq_true.mp ht
  exact same_sound he ▸ ok u hu

end MF25.PrefixFreedom.Screen
