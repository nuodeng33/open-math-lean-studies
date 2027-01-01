import FermatLaneAction

namespace FermatLane

variable {R : Type*} [CommRing R]

theorem follow {a b c t : R} (xs : List R) (h : ∀ x ∈ xs, IsRoot a b c t x) (n : ℕ) :
    pSum (n+5) xs = a*pSum (n+4) xs - b*pSum (n+3) xs + c*pSum (n+2) xs -
      t*pSum (n+1) xs + pSum n xs := by
  induction xs with
  | nil => simp [pSum]
  | cons x xs ih =>
    have hp := power_step (h x List.mem_cons_self) n
    have he := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    have e : ∀ (m : ℕ), pSum m (x::xs) = x^m + pSum m xs := by
      intro m
      simp [pSum]
    simp only [e]
    rw [he, hp]
    ring

variable (x0 x1 x2 x3 x4 : R)

local notation "A" => e1 x0 x1 x2 x3 x4
local notation "B" => e2 x0 x1 x2 x3 x4
local notation "C" => e3 x0 x1 x2 x3 x4
local notation "T" => e4 x0 x1 x2 x3 x4
local notation "X" => [x0,x1,x2,x3,x4]

theorem powers (he : e5 x0 x1 x2 x3 x4 = 1) (n : ℕ) :
    pSum (n+5) X = A*pSum (n+4) X - B*pSum (n+3) X + C*pSum (n+2) X -
      T*pSum (n+1) X + pSum n X :=
  follow X (fun _ h => in_list_root x0 x1 x2 x3 x4 he h) n

end FermatLane
