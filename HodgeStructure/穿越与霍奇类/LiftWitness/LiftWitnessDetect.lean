import LiftWitnessShuffle

namespace LiftWitness

/-- Two letters in the homogeneous part. The projected boundary ignores
words not beginning with x. These functions process the remaining suffix. -/
inductive Letter
  | x
  | y

open Letter

def ys : List Letter → ℤ
  | [] => 1
  | x::_ => 0
  | y::l => ys l

def first : List Letter → ℤ
  | x::l => ys l
  | _ => 0

def last : List Letter → ℤ
  | [x] => 1
  | y::l => last l
  | _ => 0

/-- Internal xy or yx produces a face. An initial y allows a later merge,
with boundary signs reversed. -/
def inside : List Letter → ℤ
  | [] => 0
  | x::y::l => ys l
  | x::_ => 0
  | y::l => first l - inside l

theorem inside_all (l : List Letter) :
    inside l = first l + (-1:ℤ)^l.length * last l := by
  induction l with
  | nil => simp [inside,first,last]
  | cons a l ih =>
    cases a with
    | x =>
      cases l with
      | nil => simp [inside,first,ys,last]
      | cons b l => cases b <;> simp [inside,first,ys,last]
    | y =>
      rw [show first (y::l) = 0 by rfl,show last (y::l) = last l by rfl,inside,List.length_cons,ih,pow_succ]
      ring

def boundaryScore : List Letter → ℤ
  | x::l => first l + (-1:ℤ)^(l.length+1)*last l - 2*first l + inside l
  | _ => 0

theorem every_word (l : List Letter) : boundaryScore l = 0 := by
  cases l with
  | nil => rfl
  | cons a l =>
    cases a with
    | y => rfl
    | x =>
      rw [boundaryScore,inside_all,pow_succ]
      ring

end LiftWitness
