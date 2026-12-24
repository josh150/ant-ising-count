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

/-! # The statements -/

namespace AntIsing

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {n : ℕ}

section Marks
variable [NeZero n]

/-- A word with an even number of `L` has marks that fit it with fewer than half of the phases
marked, unless its parity marks are exactly half of the phases. -/
theorem exists_marks (left : Fin n → Bool) (h : Even #{j : Fin n | left j = true})
    (hh : 2 * markCount (parityMark left) ≠ n) :
    ∃ mark, Fits mark left ∧ 2 * markCount mark < n := by
  sorry

end Marks

section Main
variable (B : Board V E) {mark : Fin n → Bool} {K : ℝ}

/-- **Equal counting is a steady law.** One move permutes the states of charge `{O}`. -/
theorem steady [NeZero n] {left : Fin n → Bool} (h : Fits mark left) (O : V) :
    Set.BijOn (B.move left) {s | B.charge mark s = {O}} {s | B.charge mark s = {O}} := by
  sorry

/-- **The ant's side.** Under equal counting of all states of charge `{O}`, each side has
probability proportional to the Ising correlation of its room with `O`. -/
theorem side_law (hm : 2 * markCount mark < n)
    (hK : Real.tanh K = markCount mark / (n - markCount mark)) (O : V) (d : E × Bool) :
    B.prob mark O (fun s => s.2 = d) = B.corr K O (B.room d) / ∑ u, B.deg u * B.corr K O u := by
  sorry

/-- **The ant's room.** Under equal counting of all states of charge `{O}`, the ant is in room `v`
with probability `deg(v) ⟨σ_O σ_v⟩ / Σ_u deg(u) ⟨σ_O σ_u⟩`, where `tanh K = m / (n - m)`. -/
theorem room_law (hm : 2 * markCount mark < n)
    (hK : Real.tanh K = markCount mark / (n - markCount mark)) (O v : V) :
    B.prob mark O (fun s => B.room s.2 = v)
      = B.deg v * B.corr K O v / ∑ u, B.deg u * B.corr K O u := by
  sorry

/-- With every phase equal and unmarked, the charge is the ant's own room. -/
theorem charge_flat {k : Fin n} (hk : mark k = false) (d : E × Bool) :
    B.charge mark (flat k d) = {B.room d} := by
  sorry

/-- The laws are about something: if `O` has a door, some state has charge `{O}`. -/
theorem exists_state (hm : 2 * markCount mark < n) {O : V} (hO : 0 < B.deg O) :
    ∃ s : State E n, B.charge mark s = {O} := by
  sorry

end Main

end AntIsing

namespace AntIsing.Torus

variable {M N n : ℕ} [NeZero M] [NeZero N]

section Even
variable (hM : 2 ∣ M) (hN : 2 ∣ N)
include hM hN

section Main
variable {mark : Fin n → Bool} {K : ℝ}

omit hM hN in
/-- The blank start, facing north at the origin, is in the sector with `O` the square on its right. -/
theorem blank_sector {k : Fin n} (hk : mark k = false) :
    InSector mark (home : Square M N) (fun _ => k, (0, 0), .N) := by
  sorry

/-- **The torus law.** Take a cyclic word with an even number of `L`. Mark the phases with an odd
number of `L` strictly before them, or else exactly the other phases, so that `m` of the `n` phases
are marked and `2m < n`. On a torus with both sides even, fix the arrival class and the charge `{O}`,
and count all states equally. Then one move permutes the states, so the law is steady. With
`tanh K = m / (n - m)` and `G h = ⟨σ_O σ_h⟩`, the tracked square is `h` with probability
`G h / Σ G`, and the ant is at the site joining `h` and `j` with probability
`(G h + G j) / (4 Σ G)`. -/
theorem torus_law [NeZero n] (word : Fin n → Bool) (even : Even #{k | word k = true})
    (hmark : mark = parityMark word ∨ mark = fun k => !parityMark word k)
    (hm : 2 * markCount mark < n)
    (hK : Real.tanh K = markCount mark / (n - markCount mark)) (O : Square M N) :
    Set.BijOn (move word) {s : State M N n | InSector mark O s} {s | InSector mark O s} ∧
    (∀ h : Square M N, prob mark O (fun s => face s.2.1 s.2.2 = h.1)
      = corr hM hN K O h / ∑ u, corr hM hN K O u) ∧
    ∀ (p : Site M N) (d : Dir) (h j : Square M N),
      h.1 = face p d → j.1 = face p (right (right d)) →
      prob mark O (fun s => s.2.1 = p)
        = (corr hM hN K O h + corr hM hN K O j) / (4 * ∑ u, corr hM hN K O u) := by
  sorry

end Main

end Even

/-- For `RRRLL` the coupling is `log (5/3) / 2`, that is `tanh K = 1/4`. -/
theorem rrrll_square_law (hM : 2 ∣ M) (hN : 2 ∣ N) (O h : Square M N) :
    prob (parityMark rrrll) O (fun s => face s.2.1 s.2.2 = h.1)
      = corr hM hN (Real.log (5 / 3) / 2) O h / ∑ u, corr hM hN (Real.log (5 / 3) / 2) O u := by
  sorry

end AntIsing.Torus

namespace AntIsing.Sampling

open Torus

variable {M N a : ℕ} [NeZero M] [NeZero N]

section Even
variable (hM : 2 ∣ M) (hN : 2 ∣ N)
include hM hN

/-- Uniform counting on the sector is stationary. -/
theorem uniform_stationary : StationaryLaw (uniform M N a) := by
  sorry

open scoped Classical in
/-- The visible law of uniform counting gives each visible state of the sector a weight
`w ^ marks` with `w = 1/(a+1)`, the same for all four corners. -/
theorem uniform_weight {X : Visible M N} (hX : InSector X) :
    visibleLaw (uniform M N a) X = (1 / (a + 1 : ℝ)) ^ marks X /
      ∑ Y : Visible M N with InSector Y, (1 / (a + 1 : ℝ)) ^ marks Y := by
  sorry

/-- The random chain is irreducible on the sector. -/
theorem irreducible (ha : 1 ≤ a) {X Y : Visible M N} (hX : InSector X) (hY : InSector Y) :
    Relation.ReflTransGen Step X Y := by
  sorry

/-- **The criterion.** Let `a ≥ 1` and let both sides of the torus be even. A stationary law of the `RᵃLL` ant
in the sector has the visible law of uniform counting if and only if, at every visible state of
positive probability whose current site is unmarked, the conditional probability that the coming move
adds a mark is `1/(a+1)`. -/
theorem criterion (ha : 1 ≤ a) {ν : State M N a → ℝ} (h : StationaryLaw ν) :
    visibleLaw ν = visibleLaw (uniform M N a) ↔
      ∀ X, 0 < visibleLaw ν X → Unmarked X → addChance ν X = 1 / (a + 1) := by
  sorry

/-- The criterion for the time averages of a single cycle. -/
theorem cycle_criterion (ha : 1 ≤ a) (s₀ : State M N a) (h₀ : InSector (visible s₀)) :
    visibleLaw (cycleLaw s₀) = visibleLaw (uniform M N a) ↔
      ∀ X, 0 < visibleLaw (cycleLaw s₀) X → Unmarked X →
        addChance (cycleLaw s₀) X = 1 / (a + 1) := by
  sorry

end Even

/-- **An ant that passes the test follows the Ising map.** Let `a ≥ 1` and let both sides of the torus be
even. If a steady law of the `RᵃLL` ant in the sector adds a mark with conditional probability `1/(a+1)`
at every visible state of positive probability whose current site is unmarked, then the ant's square is
`q` with probability `⟨σ_O σ_q⟩ / Σ_u ⟨σ_O σ_u⟩`, where `O` is the blank start's square and
`tanh K = 1/(a+1)`. -/
theorem ising_of_rate (hM : 2 ∣ M) (hN : 2 ∣ N) (ha : 1 ≤ a) {ν : State M N a → ℝ}
    (h : StationaryLaw ν)
    (rate : ∀ X, 0 < visibleLaw ν X → Unmarked X → addChance ν X = 1 / (a + 1))
    {K : ℝ} (hK : Real.tanh K = 1 / (a + 1)) (q : Square M N) :
    ∑ s with face s.2.1 s.2.2 = q.1, ν s = corr hM hN K Torus.home q / ∑ u, corr hM hN K Torus.home u := by
  sorry

end AntIsing.Sampling
