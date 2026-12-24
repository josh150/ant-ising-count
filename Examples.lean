module

public import Follow
@[expose] public section

/-! # Small checks of the definitions -/

set_option autoImplicit false

open Finset

namespace AntIsing.Torus

/-- The blank 4 × 4 torus with the ant at the origin, facing north. -/
def blank : State 4 4 5 := (fun _ => 0, (0, 0), .N)

/-- `RRRLL` first goes around a unit square: after four moves it is back at the origin. -/
example : [1, 2, 3, 4].map (fun t => ((move rrrll)^[t] blank).2.1) = [(1, 0), (1, 1), (0, 1), (0, 0)] := by
  decide

instance (s : State 2 2 5) : Decidable (InSector (parityMark rrrll) home s) := by
  unfold InSector; infer_instance

/-- On the 2 × 2 torus the sector has 2500 states of `RRRLL`. In 1412 of them the ant's square is the
start square. So the chance is 1412/2500 = 353/625. -/
example : #{s : State 2 2 5 | InSector (parityMark rrrll) home s} = 2500 := by decide +kernel

example : #{s : State 2 2 5 | InSector (parityMark rrrll) home s ∧ face s.2.1 s.2.2 = (0, 0)} = 1412 := by
  decide +kernel

end AntIsing.Torus
