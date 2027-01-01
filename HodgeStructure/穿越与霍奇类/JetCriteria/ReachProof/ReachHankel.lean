namespace ReachHankel
universe u
variable {R : Type u} {a c m : Nat} {T B : Nat → Nat → R}

def coupled (a c m : Nat) (T B : Nat → Nat → R) : Prop :=
  ∀ i j k, i ≤ a-m → j < c → k < m → T (i+k) j = B (i+j) k

theorem slide (hm : 1 ≤ m) (ha : m < a) (h : coupled a c m T B)
    {x y : Nat} (hx : x+1<a) (hy : y+1<c) : T (x+1) y=T x (y+1) := by
  let i := x-(m-1)
  let k := x-i
  have h1 : i+1 ≤ a-m := by unfold i;omega
  have h2 : k < m := by unfold k i;omega
  have eq : i+k=x := by unfold k i;omega
  have u := h (i+1) y k h1 (by omega) h2
  have v := h i (y+1) k (by omega) hy h2
  rwa [show i+1+k=x+1 by omega,show i+1+y=i+(y+1) by omega,
    ←v,eq] at u

def line (a : Nat) (T : Nat → Nat → R) (n : Nat) :=
  T (min (a-1) n) (n-min (a-1) n)

theorem diag (hm : 1 ≤ m) (ha : m < a) (h : coupled a c m T B)
    {x y : Nat} (hx : x<a) (hy : y<c) : T x y=line a T (x+y) := by
  induction y generalizing x with
  | zero =>
    unfold line
    rw [show min (a-1) (x+0)=x by omega]
    rw [show x+0-x=0 by omega]
  | succ y ih =>
    by_cases he : x+1=a
    · unfold line
      rw [show min (a-1) (x+(y+1))=x by omega]
      rw [show x+(y+1)-x=y+1 by omega]
    · rw [←slide hm ha h (by omega : x+1<a) hy,ih (by omega) (by omega),
        show x+1+y=x+(y+1) by omega]

theorem sameTable (hm : 1 ≤ m) (ha : m < a) (hc : 1 ≤ c) :
    coupled a c m T B ↔ ∃ s : Nat → R,
      (∀ x y, x<a → y<c → T x y=s (x+y)) ∧
      (∀ n k, n<a+c-m → k<m → B n k=s (n+k)) := by
  constructor
  · intro h
    refine ⟨line a T, fun _ _ => diag hm ha h,?_⟩
    intro n k hn hk
    let l := n-(c-1)
    let t := n-l
    have eq : l+t=n := by unfold t l;omega
    have e1 : l ≤ a-m := by unfold l;omega
    have e2 : t < c := by unfold t l;omega
    have b := h l t k e1 e2 hk
    rw [eq] at b
    rw [←b,diag hm ha h (by omega) e2,show l+k+t=n+k by omega]
  · rintro ⟨s,u,v⟩ i j k hi hj hk
    rw [u (i+k) j (by omega) hj,v (i+j) k (by omega) hk,show i+k+j=i+j+k by omega]

end ReachHankel
