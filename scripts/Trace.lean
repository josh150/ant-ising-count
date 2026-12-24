module

public import Follow
meta import Model

/-! Runs of the definitions for comparison with `model.py` and `sampling.py`. This is evidence about the
definitions only. No theorem uses it. -/

open Finset

/-! ## Small boards -/

/-- Side `(e, true)` has number `2 * e` and side `(e, false)` has number `2 * e + 1`. -/
meta def sideNo {e : Nat} (d : Fin e × Bool) : Nat := 2 * d.1.val + (if d.2 then 0 else 1)
meta def side (e : Nat) [NeZero e] (k : Nat) : Fin e × Bool := (Fin.ofNat e (k / 2), k % 2 == 0)

meta def countRooms {v e n : Nat} [NeZero v] [NeZero e] [NeZero n] (B : AntIsing.Board (Fin v) (Fin e))
    (left mark : Fin n → Bool) : String :=
  let all : List (AntIsing.State (Fin e) n) := (List.range (n ^ e)).flatMap fun c =>
    let tab := (List.range e).toArray.map fun i => Fin.ofNat n (c / n ^ i)
    (List.range (2 * e)).map fun k => ((fun i => tab[i.val]!), side e k)
  let good := all.filter fun s => B.charge mark s = {0}
  let rooms := (List.finRange v).map fun r => (good.filter fun s => B.room s.2 = r).length
  let kept := all.all fun s => B.charge mark (B.move left s) = B.charge mark s
  s!"{all.length} {good.length} {rooms} {kept} {(List.finRange v).map B.deg}"

meta def runBoard {v e n : Nat} [NeZero e] [NeZero n] (B : AntIsing.Board (Fin v) (Fin e))
    (left mark : Fin n → Bool) (T : Nat) : String := Id.run do
  let mut s : AntIsing.State (Fin e) n := (fun _ => 0, side e 0)
  let mut out := ""
  for _ in List.range T do
    out := out ++ s!"{sideNo s.2}:{(s.1 s.2.1).val}:{((B.charge mark s).sort (· ≤ ·)).map Fin.val} "
    let t := AntIsing.Board.move B left s
    let tab := (List.finRange e).toArray.map t.1
    s := ((fun i => tab[i.val]!), t.2)
  return out

/-- Triangle: doors 0-1, 1-2, 2-0. -/
meta def triangle : AntIsing.Board (Fin 3) (Fin 3) where
  room d := ![0, 1, 1, 2, 2, 0] ⟨2 * d.1.val + (if d.2 then 0 else 1), by have := d.1.2; split <;> omega⟩
  next := ⟨fun d => (![(2, false), (1, true), (0, false), (2, true), (1, false), (0, true)] :
      Fin 6 → Fin 3 × Bool) ⟨2 * d.1.val + (if d.2 then 0 else 1), by have := d.1.2; split <;> omega⟩,
    fun d => (![(2, false), (1, true), (0, false), (2, true), (1, false), (0, true)] :
      Fin 6 → Fin 3 × Bool) ⟨2 * d.1.val + (if d.2 then 0 else 1), by have := d.1.2; split <;> omega⟩,
    by decide, by decide⟩
  room_next := by decide

/-- Doors 0-1, 0-1 again, a door from room 1 to itself, and 1-2. In room 1 the order is
door 0, door 2, door 1, door 2 (other side), door 3. -/
meta def mixed : AntIsing.Board (Fin 3) (Fin 4) where
  room d := ![0, 1, 0, 1, 1, 1, 1, 2] ⟨2 * d.1.val + (if d.2 then 0 else 1), by have := d.1.2; split <;> omega⟩
  next := ⟨fun d => (![(1, true), (2, true), (0, true), (2, false), (1, false), (3, true), (0, false),
      (3, false)] : Fin 8 → Fin 4 × Bool)
      ⟨2 * d.1.val + (if d.2 then 0 else 1), by have := d.1.2; split <;> omega⟩,
    fun d => (![(1, true), (3, true), (0, true), (2, true), (0, false), (1, false), (2, false),
      (3, false)] : Fin 8 → Fin 4 × Bool)
      ⟨2 * d.1.val + (if d.2 then 0 else 1), by have := d.1.2; split <;> omega⟩,
    by decide, by decide⟩
  room_next := by decide

meta def w5 : Fin 5 → Bool := ![false, false, false, true, true]
meta def m5 : Fin 5 → Bool := ![false, false, false, false, true]
meta def w3 : Fin 3 → Bool := ![true, true, false]
meta def m3 : Fin 3 → Bool := ![false, true, false]

#eval IO.println ("DATA triangle RRRLL " ++ countRooms triangle w5 m5)
#eval IO.println ("DATA triangle LLR " ++ countRooms triangle w3 m3)
#eval IO.println ("DATA mixed RRRLL " ++ countRooms mixed w5 m5)
#eval IO.println ("DATA mixed LLR " ++ countRooms mixed w3 m3)
#eval IO.println ("DATA run triangle RRRLL " ++ runBoard triangle w5 m5 300)
#eval IO.println ("DATA run mixed LLR " ++ runBoard mixed w3 m3 300)

/-! ## The torus -/

meta def showDir : AntIsing.Torus.Dir → String
  | .N => "N" | .E => "E" | .S => "S" | .W => "W"

/-- Site, heading, tracked square, phase here, and marked corners of the tracked square. -/
meta def runTorus (M N n : Nat) [NeZero n] [NeZero M] [NeZero N] (word mark : Fin n → Bool) (T : Nat) :
    String := Id.run do
  let mut s : AntIsing.Torus.State M N n := (fun _ => 0, (0, 0), .N)
  let mut out := ""
  for _ in List.range T do
    let f := AntIsing.Torus.face s.2.1 s.2.2
    out := out ++ s!"{s.2.1.1.val},{s.2.1.2.val},{showDir s.2.2},{f.1.val},{f.2.val},{(s.1 s.2.1).val},{AntIsing.Torus.markedCorners mark s.1 f} "
    let t := AntIsing.Torus.move word s
    let tab := (List.range (M * N)).toArray.map fun i => t.1 ((i / N : Nat), (i % N : Nat))
    s := ((fun p => tab[p.1.val * N + p.2.val]!), t.2)
  return out

meta instance {M N n : Nat} [NeZero M] [NeZero N] (mark : Fin n → Bool) (O : AntIsing.Torus.Square M N)
    (s : AntIsing.Torus.State M N n) : Decidable (AntIsing.Torus.InSector mark O s) := by
  unfold AntIsing.Torus.InSector; infer_instance

/-- The size of the sector and the number of its states tracking each square. -/
meta def countTorus (M N n : Nat) [NeZero n] [NeZero M] [NeZero N] (mark : Fin n → Bool)
    (O : AntIsing.Torus.Square M N) : String :=
  let dirs := [AntIsing.Torus.Dir.N, .E, .S, .W]
  let good : List (AntIsing.Torus.State M N n) := (List.range (n ^ (M * N))).flatMap fun c =>
    let tab := (List.range (M * N)).toArray.map fun i => Fin.ofNat n (c / n ^ i)
    (List.range (M * N)).flatMap fun i => dirs.filterMap fun d =>
      let s : AntIsing.Torus.State M N n :=
        ((fun p => tab[p.1.val * N + p.2.val]!), ((i / N : Nat), (i % N : Nat)), d)
      if AntIsing.Torus.InSector mark O s then some s else none
  let squares := (List.range (M * N)).map fun i =>
    (good.filter fun s => AntIsing.Torus.face s.2.1 s.2.2 = (((i / N : Nat) : ZMod M), ((i % N : Nat) : ZMod N))).length
  s!"{good.length} {squares}"

#eval IO.println ("DATA run torus 4 4 RRRLL " ++ runTorus 4 4 5 w5 m5 400)
#eval IO.println ("DATA run torus 4 6 LLR " ++ runTorus 4 6 3 w3 m3 400)
#eval IO.println ("DATA torus 2 2 RRRLL " ++ countTorus 2 2 5 m5 ⟨(0, 0), by decide⟩)
#eval IO.println ("DATA torus 2 4 LLR " ++ countTorus 2 4 3 m3 ⟨(1, 1), by decide⟩)

/-! ## The definitions of the sampling theorems -/

/-- Time, site, heading, tracked square, phase here, and marked degree of the tracked square, for RRRLL on
the 4 × 4 torus from blank. -/
meta def runSampling (T : Nat) : List String := Id.run do
  let mut s : AntIsing.Sampling.State 4 4 3 := (fun _ => 0, (0, 0), .N)
  let mut out := []
  for t in List.range (T + 1) do
    let f := AntIsing.Torus.face s.2.1 s.2.2
    let g := (List.finRange 16).map fun i => s.1 ((i.val / 4 : Nat), (i.val % 4 : Nat))
    out := out ++ [s!"{t},{s.2.1.1.val},{s.2.1.2.val},{showDir s.2.2},{f.1.val},{f.2.val},{(s.1 s.2.1).val},{AntIsing.Sampling.degree (AntIsing.Sampling.visible s).1 f}"]
    -- Store the phases as a table, so that later reads stay fast.
    let s' := AntIsing.Sampling.move ((fun p => g[p.1.val * 4 + p.2.val]!), s.2)
    s := s'
  return out

#eval IO.println ("DATA run sampling 4 4 RRRLL " ++ " ".intercalate (runSampling 400))
