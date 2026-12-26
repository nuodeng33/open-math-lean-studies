import PrefixPowerSplit

/-! At a proper prefix its current highest pivot is still present after
the next gate. Restrict the next charge before enumerating pairs. At the
last gate also compare the two factor ranks with the remaining budget. -/
namespace MF25.PrefixFreedom.Screen

def allowance (m L k base x K : Nat) : Nat :=
  if K ≤ 2 then K else
    if windowOK m L (k+1) (base+3) x then
      if windowOK m L (k+1) (base+4) x then K else 3
    else 2

def candidate (ds : List Nat) (L K : Nat) : Bool :=
  (List.range (K+1)).any fun i =>
    decide (ds.getD i 0 + ds.getD (K-i) 0 ≤ L+K)

def shortPhase (m L h k : Nat) (s : Node) (next : Node → Bool) : Bool :=
  let base := value h k s.loss
  if m*m+1 < L+base then true
  else
    let K := m*m+1-L-base
    let hi := s.ds.headD 0
    let floor := if hi * 2^(m-(k+1)) < L
      then (L-1)/2^(m-(k+1))+1 else 1
    walk s k (allowance m L k base hi K) floor (2*hi)
      (fun a _ z c => next (push s a z (base+c)))

def trimmed (m L h : Nat) : Nat → Node → Bool
  | 0,_ => false
  | n+1,s =>
    let k := m-(n+1)
    if windowOK m L k s.loss (s.ds.headD 0) then
      if n == 0 then
        if candidate s.ds L (m*m+1-L-s.loss) then lastPhase m L h k s else true
      else shortPhase m L h k s fun t =>
        if gateOK s t.one.head t.one.pivot then trimmed m L h n t else true
    else true

def checkedWindow (m L h : Nat) := trimmed m L h m initial

theorem short_mono (m L h k : Nat) (s : Node) (f g : Node → Bool)
    (ok : ∀ t, f t = true → g t = true) :
    shortPhase m L h k s f = true → shortPhase m L h k s g = true := by
  unfold shortPhase
  dsimp only
  split
  · exact id
  apply power_walk_mono
  exact fun _ _ _ _ => ok _

end MF25.PrefixFreedom.Screen
