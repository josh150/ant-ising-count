module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Tactic
@[expose] public section

/-! # Counting the states of an ant

These are all the definitions that the statements use, in three parts: the ant on a finite graph with the
Ising model there, the turning ant on an even torus, and the steady laws of the ant `RᵃLL` on it.

A graph is called a board here, its vertices rooms and its edges doors. Every door has two sides, and
every side lies in a room. In each room the sides come in a fixed clockwise order. Double doors and doors
from a room to itself are allowed, and the board need not be connected. A state has a phase at every door
and an ant at one side of one door, about to read that door. -/

set_option autoImplicit false

open Finset

namespace AntIsing

/-! ## Boards -/

/-- A finite graph drawn with a clockwise order at each vertex. `V` is the set of rooms and `E` the
set of doors. The two sides of door `e` are `(e, true)` and `(e, false)`. -/
structure Board (V E : Type*) where
  /-- The room in which a side lies. -/
  room : E × Bool → V
  /-- The next side in clockwise order round its room. -/
  next : Equiv.Perm (E × Bool)
  /-- The next side is in the same room. -/
  room_next : ∀ d, room (next d) = room d

/-- The other side of the same door. -/
def flip {E : Type*} (d : E × Bool) : E × Bool := (d.1, !d.2)

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {n : ℕ}

/-- The number of sides in a room. This is the degree of the vertex. -/
def Board.deg (B : Board V E) (v : V) : ℕ := #{d | B.room d = v}

/-! ## The ant -/

/-- A phase at every door, and the side the ant faces. -/
abbrev State (E : Type*) (n : ℕ) := (E → Fin n) × (E × Bool)

/-- One move, for the cyclic word whose letter at phase `k` is `L` when `left k` is true and `R`
otherwise. Read the phase of the door ahead and advance it by one, cyclically. On `R`, turn to the
next side in the room. On `L`, go through the door and turn to the side after it in the new room. -/
def Board.move [NeZero n] (B : Board V E) (left : Fin n → Bool) (s : State E n) : State E n :=
  (Function.update s.1 s.2.1 (s.1 s.2.1 + 1),
    B.next (if left (s.1 s.2.1) then flip s.2 else s.2))

/-- The marks fit the word: reading an `L` changes the mark and reading an `R` keeps it, also from
the last phase back to the first. -/
def Fits [NeZero n] (mark left : Fin n → Bool) : Prop :=
  ∀ k, mark (k + 1) = xor (mark k) (left k)

/-- `m`, the number of marked phases. -/
def markCount (mark : Fin n → Bool) : ℕ := #{k | mark k = true}

/-- Mark the phases with an odd number of `L` strictly before them. -/
def parityMark [NeZero n] (left : Fin n → Bool) (k : Fin n) : Bool :=
  decide (Odd #{j : Fin n | j < k ∧ left j = true})

/-! ## The charge -/

/-- The doors whose phase is marked. -/
def marked (mark : Fin n → Bool) (s : State E n) : Finset E := {e | mark (s.1 e) = true}

/-- The number of sides in room `v` that belong to doors in `A`. -/
def Board.markedDeg (B : Board V E) (A : Finset E) (v : V) : ℕ := #{d | d.1 ∈ A ∧ B.room d = v}

/-- The rooms with an odd number of marked sides, with the ant's room switched in or out. -/
def Board.charge (B : Board V E) (mark : Fin n → Bool) (s : State E n) : Finset V :=
  {v | Odd (B.markedDeg (marked mark s) v + if v = B.room s.2 then 1 else 0)}

/-- The share of a set of states when all states of charge `{O}` count equally. -/
noncomputable def Board.prob (B : Board V E) (mark : Fin n → Bool) (O : V)
    (P : State E n → Prop) [DecidablePred P] : ℝ :=
  (#{s | B.charge mark s = {O} ∧ P s} : ℝ) / #{s | B.charge mark s = {O}}

/-! ## The Ising model on the board -/

/-- The sum over doors of the product of the two spins. Spins are `1` or `-1`. -/
def Board.agree (B : Board V E) (σ : V → ℤˣ) : ℝ :=
  ∑ e, ((σ (B.room (e, true)) : ℤ) : ℝ) * ((σ (B.room (e, false)) : ℤ) : ℝ)

/-- `⟨σ_u σ_v⟩` for zero-field Ising spins on the rooms, with coupling `K` at every door. -/
noncomputable def Board.corr (B : Board V E) (K : ℝ) (u v : V) : ℝ :=
  (∑ σ : V → ℤˣ, ((σ u : ℤ) : ℝ) * ((σ v : ℤ) : ℝ) * Real.exp (K * B.agree σ)) /
    ∑ σ : V → ℤˣ, Real.exp (K * B.agree σ)

/-- The blank-like state: one phase at every door, the ant at side `d`. -/
def flat (k : Fin n) (d : E × Bool) : State E n := (fun _ => k, d)

end AntIsing

/-! # The turning ant on an even torus

East and south are positive. A square is named by its northwest corner. A state is recorded before
the ant turns, with the heading it arrived in. -/

namespace AntIsing.Torus

/-! ## The ant -/

inductive Dir | N | E | S | W
  deriving DecidableEq

instance : Fintype Dir := ⟨{.N, .E, .S, .W}, fun d => by cases d <;> decide⟩

def right : Dir → Dir | .N => .E | .E => .S | .S => .W | .W => .N
def left : Dir → Dir | .N => .W | .W => .S | .S => .E | .E => .N

/-- Sites of the `M × N` torus. -/
abbrev Site (M N : ℕ) := ZMod M × ZMod N

variable {M N n : ℕ}

/-- One step forward. -/
def go (p : Site M N) : Dir → Site M N
  | .N => (p.1, p.2 - 1) | .E => (p.1 + 1, p.2) | .S => (p.1, p.2 + 1) | .W => (p.1 - 1, p.2)

/-- A phase at every site, the ant's site, and the direction it arrived in. -/
abbrev State (M N n : ℕ) := (Site M N → Fin n) × Site M N × Dir

/-- The heading after reading phase `k`. The word has `L` at phase `k` when `word k` is true and `R`
otherwise. -/
def turn (word : Fin n → Bool) (k : Fin n) (d : Dir) : Dir := if word k then left d else right d

/-- One move. Read the phase here, advance it by one cyclically, turn, and step forward. -/
def move [NeZero n] (word : Fin n → Bool) (s : State M N n) : State M N n :=
  (Function.update s.1 s.2.1 (s.1 s.2.1 + 1),
    go s.2.1 (turn word (s.1 s.2.1) s.2.2), turn word (s.1 s.2.1) s.2.2)

/-! ## The arrival class and the charge -/

/-- The square on the ant's right. -/
def face (p : Site M N) : Dir → Site M N
  | .N => p | .E => (p.1 - 1, p.2) | .S => (p.1 - 1, p.2 - 1) | .W => (p.1, p.2 - 1)

/-- Even coordinate sum. This is meaningful on the torus when both sides are even. -/
def EvenSite (p : Site M N) : Prop := (p.1.val + p.2.val) % 2 = 0

instance (p : Site M N) : Decidable (EvenSite p) := by unfold EvenSite; infer_instance

/-- The tracked squares: one colour of the checkerboard. -/
abbrev Square (M N : ℕ) := {q : Site M N // EvenSite q}

/-- The number of marked corners of square `q`. -/
def markedCorners (mark : Fin n → Bool) (f : Site M N → Fin n) (q : Site M N) : ℕ :=
  (mark (f q)).toNat + (mark (f (q.1 + 1, q.2))).toNat + (mark (f (q.1 + 1, q.2 + 1))).toNat
    + (mark (f (q.1, q.2 + 1))).toNat

/-- The arrival class of a blank start, and charge `{O}`. The ant arrives north or south exactly at
even sites. Among tracked squares, with the one on the ant's right switched in or out, `O` is the
only one with an odd number of marked corners. -/
def InSector (mark : Fin n → Bool) (O : Square M N) (s : State M N n) : Prop :=
  (EvenSite s.2.1 ↔ s.2.2 = .N ∨ s.2.2 = .S) ∧
  ∀ q, EvenSite q →
    (Odd (markedCorners mark s.1 q + if q = face s.2.1 s.2.2 then 1 else 0) ↔ q = O.1)

variable [NeZero M] [NeZero N]

/-- The start square `(0,0)`. -/
def home : Square M N := ⟨(0, 0), by simp [EvenSite]⟩

open scoped Classical in
/-- The share of a set of states when all states of the sector count equally. -/
noncomputable def prob (mark : Fin n → Bool) (O : Square M N) (P : State M N n → Prop) : ℝ :=
  (#{s : State M N n | InSector mark O s ∧ P s} : ℝ) / #{s : State M N n | InSector mark O s}

/-! ## The Ising model on the tracked squares -/

omit [NeZero M] [NeZero N] in
theorem parity (hM : 2 ∣ M) (hN : 2 ∣ N) [NeZero M] [NeZero N] (p : Site M N) :
    EvenSite p ↔ ZMod.castHom hM (ZMod 2) p.1 + ZMod.castHom hN (ZMod 2) p.2 = 0 := by
  have e : ((p.1.val + p.2.val : ℕ) : ZMod 2)
      = ZMod.castHom hM (ZMod 2) p.1 + ZMod.castHom hN (ZMod 2) p.2 := by
    rw [Nat.cast_add, ZMod.natCast_val, ZMod.natCast_val]; rfl
  rw [← e, ZMod.natCast_eq_zero_iff, EvenSite, Nat.dvd_iff_mod_eq_zero]

variable (hM : 2 ∣ M) (hN : 2 ∣ N)

/-- The tracked square that meets `q` at its southeast corner. -/
def southeast (q : Square M N) : Square M N :=
  ⟨(q.1.1 + 1, q.1.2 + 1), by
    have h := q.2
    rw [parity hM hN] at h ⊢
    simp only [map_add, map_one]
    rw [add_add_add_comm, h]; decide⟩

/-- The tracked square that meets `q` at its northeast corner. -/
def northeast (q : Square M N) : Square M N :=
  ⟨(q.1.1 + 1, q.1.2 - 1), by
    have h := q.2
    rw [parity hM hN] at h ⊢
    simp only [map_add, map_sub, map_one]
    rw [add_add_sub_cancel, h]⟩

/-- The sum of the product of the two spins over all pairs of tracked squares that meet at a corner.
Each pair meets either at a southeast or at a northeast corner of one of the two. -/
def agree (σ : Square M N → ℤˣ) : ℝ :=
  ∑ q, (((σ q : ℤ) : ℝ) * ((σ (southeast hM hN q) : ℤ) : ℝ)
    + ((σ q : ℤ) : ℝ) * ((σ (northeast hM hN q) : ℤ) : ℝ))

/-- `⟨σ_u σ_v⟩` for zero-field Ising spins on the tracked squares, with coupling `K` between squares
that meet at a corner. -/
noncomputable def corr (K : ℝ) (u v : Square M N) : ℝ :=
  (∑ σ : Square M N → ℤˣ, ((σ u : ℤ) : ℝ) * ((σ v : ℤ) : ℝ) * Real.exp (K * agree hM hN σ)) /
    ∑ σ : Square M N → ℤˣ, Real.exp (K * agree hM hN σ)

/-- `RRRLL`: right at phases 0, 1, 2 and left at phases 3, 4. -/
def rrrll : Fin 5 → Bool := ![false, false, false, true, true]

end AntIsing.Torus

/-! # Steady laws of the ant RᵃLL on an even torus -/

namespace AntIsing.Sampling

open Torus

variable {M N a : ℕ}

/-- The cyclic word `RᵃLL`: right at phases `0, …, a-1`, left at phases `a` and `a+1`. -/
def word (a : ℕ) (k : Fin (a + 2)) : Bool := decide (a ≤ k.val)

/-- A state of the `RᵃLL` ant on the `M × N` torus. -/
abbrev State (M N a : ℕ) := Torus.State M N (a + 2)

/-- One move of the `RᵃLL` ant. -/
def move (s : State M N a) : State M N a := Torus.move (word a) s

/-! ## What is visible -/

/-- The marks, the ant's site and its heading. -/
abbrev Visible (M N : ℕ) := (Site M N → Bool) × Site M N × Dir

/-- A site is marked when it is at its last phase, `a+1`: an odd number of its `L`s are used. All
other phases look the same. -/
def visible (s : State M N a) : Visible M N := (fun p => decide (s.1 p = Fin.last (a + 1)), s.2)

/-- The site about to be read is unmarked. -/
def Unmarked (X : Visible M N) : Prop := X.1 X.2.1 = false

instance (X : Visible M N) : Decidable (Unmarked X) := by unfold Unmarked; infer_instance

/-- The coming move adds a mark: the phase here is `a`, the first `L`. See `adds_iff`. -/
def Adds (s : State M N a) : Prop := (s.1 s.2.1).val = a

instance (s : State M N a) : Decidable (Adds s) := by unfold Adds; infer_instance

/-- Number of marked corners of the square `q`. -/
def degree (A : Site M N → Bool) (q : Site M N) : ℕ :=
  (A q).toNat + (A (q.1 + 1, q.2)).toNat + (A (q.1 + 1, q.2 + 1)).toNat + (A (q.1, q.2 + 1)).toNat

/-- The arrival class and conserved charge of the blank start. The ant arrives vertically exactly at
even sites. Among even squares, the number of marked corners is odd exactly at the squares that are one
but not both of home and the tracked square. -/
def InSector (X : Visible M N) : Prop :=
  (EvenSite X.2.1 ↔ X.2.2 = .N ∨ X.2.2 = .S) ∧
  ∀ q, EvenSite q → (degree X.1 q % 2 = 1 ↔ ¬(q = (0, 0) ↔ q = face X.2.1 X.2.2))

/-! ## Laws -/

open scoped Classical in
/-- A probability on the full states of the sector that one move leaves unchanged. -/
structure StationaryLaw [NeZero M] [NeZero N] (ν : State M N a → ℝ) : Prop where
  nonneg : ∀ s, 0 ≤ ν s
  total : ∑ s, ν s = 1
  sector : ∀ s, ν s ≠ 0 → InSector (visible s)
  invariant : ∀ t, ∑ s with move s = t, ν s = ν t

variable [NeZero M] [NeZero N]

/-- The probability of each visible state. -/
def visibleLaw (ν : State M N a → ℝ) (X : Visible M N) : ℝ := ∑ s with visible s = X, ν s

/-- The conditional probability that the coming move adds a mark, given the whole visible state. -/
noncomputable def addChance (ν : State M N a → ℝ) (X : Visible M N) : ℝ :=
  (∑ s with visible s = X ∧ Adds s, ν s) / visibleLaw ν X

open scoped Classical in
/-- Equal weight on every full state of the sector. -/
noncomputable def uniform (M N a : ℕ) [NeZero M] [NeZero N] (s : State M N a) : ℝ :=
  if InSector (visible s) then 1 / (#{t : State M N a | InSector (visible t)} : ℝ) else 0

/-- Number of marked sites. -/
def marks (X : Visible M N) : ℕ := #{p | X.1 p = true}

open scoped Classical in
/-- The share of time spent in each state over one period of the cycle through `s₀`. -/
noncomputable def cycleLaw (s₀ : State M N a) (t : State M N a) : ℝ :=
  (#{i ∈ range (Function.minimalPeriod move s₀) | move^[i] s₀ = t} : ℝ)
    / Function.minimalPeriod move s₀

/-! ## The random comparison chain -/

/-- Turn right and step. The marks do not change. -/
def scan (X : Visible M N) : Visible M N := (X.1, go X.2.1 (right X.2.2), right X.2.2)
/-- Turn left and step. The mark here is toggled. -/
def cross (X : Visible M N) : Visible M N :=
  (Function.update X.1 X.2.1 (!X.1 X.2.1), go X.2.1 (left X.2.2), left X.2.2)

/-- Moves that the random chain makes with positive probability when `a ≥ 1`: always cross at a
marked site, and cross with chance `1/(a+1)` or else scan at an unmarked one. -/
def Step (X Y : Visible M N) : Prop := Y = cross X ∨ (Unmarked X ∧ Y = scan X)

end AntIsing.Sampling
