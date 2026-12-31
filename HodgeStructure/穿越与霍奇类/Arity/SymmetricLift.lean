import BitWindows

namespace BitWindows.Bits

variable {W X Y : Type*} [AddCommGroup W] [AddCommGroup Y]
  {B : Bits W X} {k : ℕ} {v : (X → ℤ) → Y}

theorem boundary (hk : 1 ≤ k) (h : B.Coherent v k)
    {l m : List W} (p : l.Perm m) (hl : l.length ≤ k+1) :
    B.extend k v l = B.extend k v m := by
  have hm := p.length_eq
  by_cases s : l.length ≤ k
  · rw [B.short k v s, B.short k v (l := m) (by omega), B.rearrange p]
  obtain ⟨f,hf⟩ := h l hl
  rw [step hk hf (l := l) (by omega) (fun _ it => it),
    step hk hf (l := m) (by omega) p.symm.subset, B.rearrange p]

theorem interchange (hk : 1 ≤ k) (h : B.Coherent v k)
    (a b : W) (t front : List W) :
    B.extend k v (front ++ a::b::t) = B.extend k v (front ++ b::a::t) := by
  by_cases hsmall : (front ++ a::b::t).length ≤ k+1
  · exact boundary hk h ((List.Perm.swap b a t).append_left front) hsmall
  cases front with
  | nil =>
    simp only [List.nil_append, List.length_cons] at hsmall ⊢
    rw [B.long k v a b (by omega), B.long k v b a (by omega), add_comm a b,
      add_comm (B.extend k v (a::t))]
  | cons x q =>
    cases q with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.length_cons] at hsmall ⊢
      have hn : k < t.length+2 := by omega
      rw [B.long k v x a (by simp; omega), B.long k v (t := a::t) x b (by simp; omega),
        B.long k v x b hn, B.long k v a b hn, B.long k v (x+a) b hn,
        B.long k v x a hn, B.long k v b a hn, B.long k v (x+b) a hn,
        add_assoc x a b, add_assoc x b a, add_comm a b]
      abel
    | cons y r =>
      simp only [List.cons_append, List.length_append, List.length_cons] at hsmall ⊢
      rw [B.long k v x y (by simp; omega), B.long k v x y (by simp; omega)]
      exact congrArg₂ (· - ·)
        (congrArg₂ (· + ·) (interchange hk h a b t (x::r))
          (interchange hk h a b t (y::r)))
        (interchange hk h a b t ((x+y)::r))
termination_by front.length
decreasing_by all_goals simp

theorem permFront (hk : 1 ≤ k) (h : B.Coherent v k)
    {l m : List W} (p : l.Perm m) (front : List W) :
    B.extend k v (front ++ l) = B.extend k v (front ++ m) := by
  induction p generalizing front with
  | nil => rfl
  | cons a _ ih => simpa using ih (front ++ [a])
  | swap a b t => exact interchange hk h b a t front
  | trans _ _ ih jh => exact (ih front).trans (jh front)

theorem symmetric (hk : 1 ≤ k) (h : B.Coherent v k)
    {l m : List W} (p : l.Perm m) : B.extend k v l = B.extend k v m :=
  permFront hk h p []

theorem zeroValue (hk : 1 ≤ k) (h : B.Coherent v k)
    (t : List W) : B.extend k v (0::t) = 0 := by
  induction t with
  | nil =>
    obtain ⟨f,hf⟩ := h [0] (by simp)
    rw [B.short k v (l := [0]) hk, hf [0] hk (B.subsetMon (fun _ it => it)),
      B.constantOff, map_zero]
  | cons a t ih =>
    by_cases ha : (0::a::t).length ≤ k
    · obtain ⟨f,hf⟩ := h (0::a::t) (by omega)
      rw [B.short k v ha, hf _ ha (B.subsetMon (fun _ it => it)), B.constantOff, map_zero]
    · simp only [List.length_cons] at ha
      rw [B.long k v 0 a (by omega),zero_add,ih,zero_add,sub_self]

theorem compress (hk : 1 ≤ k) (h : B.Coherent v k)
    (a : W) (t : List W) :
    B.extend k v (a::a::t) =
      (if t.length+2 ≤ k then 1 else 2 : ℤ) • B.extend k v (a::t) := by
  by_cases ha : t.length+2 ≤ k
  · rw [ite_eq_left ha, one_smul,
      B.short k v (l := a::a::t) ha, B.short k v (l := a::t) (by simp; omega), B.square]
  · rw [ite_eq_right ha, B.long k v a a (by omega), B.twice, zeroValue hk h, sub_zero,
      two_smul]

theorem expand (h : B.Coherent v k) (a b : W) (t : List W) :
    B.extend k v ((a+b)::t) =
      B.extend k v (a::t) + B.extend k v (b::t) -
        (if t.length+2 ≤ k then 2 else 1 : ℤ) • B.extend k v (a::b::t) := by
  by_cases ha : t.length+2 ≤ k
  · have ht : t.length+1 ≤ k := by omega
    obtain ⟨f,hf⟩ := h (a::b::t) (by simp; omega)
    have hi : a::t ⊆ a::b::t := fun _ it => by simp at it ⊢; tauto
    have hj : b::t ⊆ a::b::t := fun _ it => by simp at it ⊢; tauto
    have all : a::b::t ⊆ a::b::t := fun _ it => it
    rw [ite_eq_left ha, two_smul, B.short k v (l := (a+b)::t) ht,
      B.short k v (l := a::t) ht, B.short k v (l := b::t) ht,
      B.short k v (l := a::b::t) ha,
      hf ((a+b)::t) ht (B.sumMon all), hf (a::t) ht (B.subsetMon hi),
      hf (b::t) ht (B.subsetMon hj), hf (a::b::t) ha (B.subsetMon all),
      ← map_add f (B.mon (a::b::t)), ← B.identity, map_sub, map_add]
    abel
  · rw [ite_eq_right ha, one_smul, B.long k v a b (by omega)]
    abel

end BitWindows.Bits
