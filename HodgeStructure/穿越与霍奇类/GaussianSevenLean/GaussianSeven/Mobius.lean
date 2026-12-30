/-!
Weighted inclusion-exclusion at the possible fixed-space dimensions.
Uses arbitrary signed integer weights after a common clearing of denominators.
No class counts, cycle computations or analytic inputs are generated here.
-/
namespace GaussianSeven

inductive Fixed where
  | zero
  | line
  | plane

def lines : Fixed → Int
 | .zero => 0
 | .line => 1
 | .plane => 6

def planes : Fixed → Int
 | .plane => 1
 | _ => 0

def keep : Fixed → Int
 | .zero => 1
 | _ => 0

def stat (f : Fixed → Int) : List (Fixed × Int) → Int
 | [] => 0
 | (q,w) :: xs => f q*w + stat f xs

def full (_ : Fixed) : Int := 1

theorem one_atom (q : Fixed) (w : Int) :
    keep q*w + lines q*w = full q*w + 5*(planes q*w) := by
  cases q <;> simp only [keep,lines,full,planes] <;> omega

theorem weighted (xs : List (Fixed × Int)) :
    stat keep xs + stat lines xs = stat full xs + 5*stat planes xs := by
  induction xs with
  | nil => simp only [stat];omega
  | cons a xs ih =>
    obtain ⟨q,w⟩ := a
    have h := one_atom q w
    simp only [stat]
    omega

theorem cancellation (xs : List (Fixed × Int)) (s d : Int)
    (hs : 4*stat lines xs=s)
    (hd : 96*stat planes xs=d) :
    96*stat keep xs + 24*s = 96*stat full xs + 5*d := by
  have h := weighted xs
  omega

theorem positive (xs : List (Fixed × Int)) (N : Int) (hn : 0<N)
    (he : stat full xs = N*3246598277913991)
    (hs : 4*stat lines xs = N*(8*4930428179020773))
    (hd : 96*stat planes xs = N*(32*4145901784242933)) :
    64 * stat keep xs = N*131072*144325306125 ∧ 0<stat keep xs ∧
    ∃ w, (Fixed.zero,w) ∈ xs ∧ 0<w := by
  have hm := cancellation xs _ _ hs hd
  have h0 : 0 < stat keep xs := by omega
  refine ⟨by omega, h0, ?_⟩
  clear he hs hd hm hn N
  induction xs with
  | nil => simp only [stat] at h0;omega
  | cons a xs ih =>
    obtain ⟨q,w⟩ := a
    rw [stat] at h0
    by_cases hx : 0<stat keep xs
    · obtain ⟨u,hu,pu⟩ := ih hx
      exact ⟨u,List.mem_cons_of_mem _ hu,pu⟩
    · cases q <;> simp only [keep] at h0
      · exact ⟨w,List.mem_cons_self,by omega⟩
      all_goals omega

end GaussianSeven
