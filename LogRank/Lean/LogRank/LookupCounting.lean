module

public import LogRank.LookupSums

/-! Count an unsuccessful projection by the bad list and the
colliding pair at each position. No additional alphabet is charged
for the position of a differing bit. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Literals

open Finset Profile
variable {X Y : Type} {f : X → Y → Bool} {b : Bool}
  {m n d k r h : ℕ}

variable {G : Type} [AddCommGroup G] {l q t : ℕ}

def firstDiff [NeZero t] (y z : Word t) : Fin t :=
  if h : ∃ j, y j ≠ z j then Classical.choose h else 0

theorem firstDiff_ne [NeZero t] {y z : Word t} (hne : y ≠ z) :
    y (firstDiff y z) ≠ z (firstDiff y z) := by
  have h := Function.ne_iff.mp hne
  rw [firstDiff,dite_eq_left h]
  exact Classical.choose_spec h

variable [NeZero t]

theorem size_limit [Fintype G] (bad : ∀ a : Fin l → Fin t → G, ¬ Hashes a) :
    Fintype.card G ^ l ≤ (2^t)^t*(t*t)^l := by
  classical
  choose w u v j e using fun a => pivot (bad a)
  let k := fun a i => firstDiff (w a (u a i)) (w a (v a i))
  let Code := Fin l → Fin t → G
  let encode (p : Code × (Fin l → G)) :
      Code × ((Fin t → Word t) × (Fin l → Fin t × Fin t)) :=
    (fun i => Function.update (p.1 i) (k p.1 i) (p.2 i),
      w p.1,fun i => (u p.1 i,v p.1 i))
  have hi : Function.Injective encode := by
    rintro ⟨a,b⟩ ⟨a',b'⟩ he
    obtain ⟨hp,hw,hj⟩ := Prod.mk.inj he |>.imp_right Prod.mk.inj
    change w a = w a' at hw
    have hh (i : Fin l) : a i = a' i ∧ b i = b' i := by
      have hu : u a i = u a' i := (Prod.mk.inj (congrFun hj i)).1
      have hv : v a i = v a' i := (Prod.mk.inj (congrFun hj i)).2
      have hk : k a' i = k a i := by simp only [k,← hw,← hu,← hv]
      have ht : Function.update (a i) (k a i) (b i) =
          Function.update (a' i) (k a' i) (b' i) := congrFun hp i
      rw [hk] at ht
      have hz := (e a' i).1
      rw [← hw,← hu,← hv] at hz
      have hn : w a (u a i) ≠ w a (v a i) := fun eq => (e a i).2 (congrFun eq _)
      exact ⟨recover (firstDiff_ne hn) (fun r hr => by
        simpa only [Function.update_of_ne (show r ≠ k a i from hr)] using congrFun ht r)
        (e a i).1 hz,by simpa using congrFun ht (k a i)⟩
    exact Prod.ext (funext fun i => (hh i).1) (funext fun i => (hh i).2)
  have hx := Fintype.card_le_of_injective encode hi
  apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := Code))
  simpa only [Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,Word,Fintype.card_bool] using hx

theorem obtain_hash (t : ℕ) [NeZero t] (q : ℕ) [NeZero q] (hq : q = rangeSize t) :
    ∃ a : Fin (count t) → Fin t → Fin q, Hashes a := by
  have ht := NeZero.pos t
  by_contra! h
  have hh := size_limit h
  rw [Fintype.card_fin,hq,rangeSize,mul_pow,← pow_mul] at hh
  have he : count t ≤ t*t := Nat.le_of_not_lt fun hn =>
    (Nat.le_of_mul_le_mul_right hh (by positivity)).not_gt (Nat.pow_lt_pow_right (by decide) hn)
  exact (Nat.not_succ_le_self _ he)

end LogRank.Literals
