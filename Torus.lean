module

public import Count
@[expose] public section

/-! # The even torus as a board

The rooms are the tracked squares and the doors are the sites. The count on boards then gives the law of
the turning ant. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Finset

namespace AntIsing.Torus

variable {M N n : ℕ} [NeZero M] [NeZero N]

/-! ## The board -/

/-- The heading of side `b` of site `p`: north or south at an even site, east or west at an odd one. -/
def dirOf (p : Site M N) (b : Bool) : Dir :=
  if EvenSite p then (if b then .N else .S) else (if b then .E else .W)

def bit : Dir → Bool | .N => true | .E => true | .S => false | .W => false

/-- The pose `(p, d)` is in the arrival class. -/
def Class (p : Site M N) (d : Dir) : Prop := EvenSite p ↔ d = .N ∨ d = .S

omit [NeZero M] [NeZero N] in
theorem class_dirOf (p : Site M N) (b : Bool) : Class p (dirOf p b) := by
  unfold Class dirOf; by_cases h : EvenSite p <;> cases b <;> simp [h]

omit [NeZero M] [NeZero N] in
theorem dirOf_bit {p : Site M N} {d : Dir} (h : Class p d) : dirOf p (bit d) = d := by
  unfold Class at h; unfold dirOf
  by_cases hp : EvenSite p <;> cases d <;> simp_all [bit]

omit [NeZero M] [NeZero N] in
theorem bit_dirOf (p : Site M N) (b : Bool) : bit (dirOf p b) = b := by
  unfold dirOf; split <;> cases b <;> rfl

omit [NeZero M] [NeZero N] in
theorem dirOf_not (p : Site M N) (b : Bool) : right (dirOf p (!b)) = left (dirOf p b) := by
  unfold dirOf; split <;> cases b <;> rfl

/-- The site from which a step in direction `d` leads to `p`. -/
def back (p : Site M N) : Dir → Site M N
  | .N => (p.1, p.2 + 1) | .E => (p.1 - 1, p.2) | .S => (p.1, p.2 - 1) | .W => (p.1 + 1, p.2)

omit [NeZero M] [NeZero N] in
theorem go_back (p : Site M N) (d : Dir) : go (back p d) d = p := by cases d <;> simp [go, back]
omit [NeZero M] [NeZero N] in
theorem back_go (p : Site M N) (d : Dir) : back (go p d) d = p := by cases d <;> simp [go, back]
omit [NeZero M] [NeZero N] in
theorem face_right (p : Site M N) (d : Dir) : face (go p (right d)) (right d) = face p d := by
  cases d <;> simp [face, go, right]
theorem right_left (d : Dir) : right (left d) = d := by cases d <;> rfl
theorem left_right (d : Dir) : left (right d) = d := by cases d <;> rfl

section Even
variable (hM : 2 ∣ M) (hN : 2 ∣ N)
include hM hN

theorem even_go (p : Site M N) (d : Dir) : EvenSite (go p d) ↔ ¬ EvenSite p := by
  obtain ⟨x, y⟩ := p
  cases d <;> simp only [go, parity hM hN, map_add, map_sub, map_one] <;>
    generalize ZMod.castHom hM (ZMod 2) x = u <;> generalize ZMod.castHom hN (ZMod 2) y = v <;>
    revert u v <;> decide

theorem even_back (p : Site M N) (d : Dir) : EvenSite (back p d) ↔ ¬ EvenSite p := by
  have := even_go hM hN (back p d) d
  rw [go_back] at this; tauto

theorem class_go {p : Site M N} {d d' : Dir} (h : Class p d) (hd : d' = right d ∨ d' = left d) :
    Class (go p d') d' := by
  unfold Class at *
  rw [even_go hM hN]
  rcases hd with rfl | rfl <;> cases d <;> simp_all [right, left]

theorem class_back {p : Site M N} {d : Dir} (h : Class p d) : Class (back p d) (left d) := by
  unfold Class at *
  rw [even_back hM hN]
  cases d <;> simp_all [left]

theorem even_face {p : Site M N} {d : Dir} (h : Class p d) : EvenSite (face p d) := by
  obtain ⟨x, y⟩ := p
  unfold Class at h
  cases d <;> simp only [face, parity hM hN, map_sub, map_one] at h ⊢ <;>
    simp only [reduceCtorEq, or_false, false_or, or_self, iff_true, iff_false] at h <;>
    generalize ZMod.castHom hM (ZMod 2) x = u at * <;>
    generalize ZMod.castHom hN (ZMod 2) y = v at * <;> revert u v <;> decide

/-- The torus as a board. The room of a side is the square on the right of the ant in that pose. The
next side is reached by turning right and stepping. -/
def board : Board (Square M N) (Site M N) where
  room d := ⟨face d.1 (dirOf d.1 d.2), even_face hM hN (class_dirOf _ _)⟩
  next :=
    { toFun := fun d => (go d.1 (right (dirOf d.1 d.2)), bit (right (dirOf d.1 d.2)))
      invFun := fun d => (back d.1 (dirOf d.1 d.2), bit (left (dirOf d.1 d.2)))
      left_inv := fun ⟨p, b⟩ => by
        have h := class_go hM hN (class_dirOf p b) (.inl rfl)
        simp only [dirOf_bit h, back_go, left_right, bit_dirOf]
      right_inv := fun ⟨p, b⟩ => by
        have h := class_back hM hN (class_dirOf p b)
        simp only [dirOf_bit h, right_left, go_back, bit_dirOf] }
  room_next := fun ⟨p, b⟩ => by
    have h := class_go hM hN (class_dirOf p b) (.inl rfl)
    simp only [Equiv.coe_fn_mk, dirOf_bit h, face_right]

omit hM hN in
/-- A state of the board as a state of the turning ant. -/
def lift (s : AntIsing.State (Site M N) n) : State M N n := (s.1, s.2.1, dirOf s.2.1 s.2.2)

omit hM hN in
theorem lift_injective : Function.Injective (lift : AntIsing.State (Site M N) n → State M N n) := by
  rintro ⟨f, p, b⟩ ⟨g, q, c⟩ h
  obtain ⟨rfl, h⟩ := Prod.mk.inj h
  obtain ⟨rfl, h⟩ := Prod.mk.inj h
  have := congrArg bit h
  rw [bit_dirOf, bit_dirOf] at this
  exact congrArg (fun b => (f, p, b)) this

omit hM hN in
theorem lift_surj {t : State M N n} (h : Class t.2.1 t.2.2) : ∃ s, lift s = t :=
  ⟨(t.1, t.2.1, bit t.2.2), by simp [lift, dirOf_bit h]⟩

/-- The two moves agree. -/
theorem lift_move [NeZero n] (word : Fin n → Bool) (s : AntIsing.State (Site M N) n) :
    lift ((board hM hN).move word s) = move word (lift s) := by
  obtain ⟨f, p, b⟩ := s
  cases h : word (f p)
  · have c := class_go hM hN (class_dirOf p b) (.inl rfl)
    simp [Board.move, lift, move, turn, h, board, dirOf_bit c]
  · have c := class_go hM hN (class_dirOf p b) (.inr rfl)
    simp [Board.move, lift, move, turn, h, board, flip, dirOf_not, dirOf_bit c]

omit hM hN [NeZero M] [NeZero N] in
/-- The corner of `q` at which an ant with heading `d` has `q` on its right. -/
def corner (q : Site M N) : Dir → Site M N
  | .N => q | .E => (q.1 + 1, q.2) | .S => (q.1 + 1, q.2 + 1) | .W => (q.1, q.2 + 1)

omit hM hN [NeZero M] [NeZero N] in
theorem corner_face (p : Site M N) (d : Dir) : corner (face p d) d = p := by
  cases d <;> simp [corner, face]
omit hM hN [NeZero M] [NeZero N] in
theorem face_corner (q : Site M N) (d : Dir) : face (corner q d) d = q := by
  cases d <;> simp [corner, face]

theorem class_corner (q : Square M N) (d : Dir) : Class (corner q.1 d) d := by
  obtain ⟨⟨x, y⟩, h⟩ := q
  unfold Class
  cases d <;> simp only [corner, parity hM hN, map_add, map_one] at h ⊢ <;>
    simp only [reduceCtorEq, or_false, false_or, or_self, iff_true, iff_false] <;>
    generalize ZMod.castHom hM (ZMod 2) x = u at * <;>
    generalize ZMod.castHom hN (ZMod 2) y = v at * <;> revert u v <;> decide

/-- The four sides in a room are the four corners of the square. -/
theorem sum_room (q : Square M N) (P : Site M N → Prop) [DecidablePred P] :
    #{d : Site M N × Bool | P d.1 ∧ (board hM hN).room d = q}
      = ∑ d : Dir, if P (corner q.1 d) then 1 else 0 := by
  rw [← card_filter]
  symm
  refine card_bij (fun d _ => (corner q.1 d, bit d)) (fun d hd => ?_) (fun d _ d' _ h => ?_)
    (fun ⟨p, b⟩ h => ?_)
  · have c := class_corner hM hN q d
    simp only [mem_filter, mem_univ, true_and] at hd ⊢
    exact ⟨hd, Subtype.ext (by simp [board, dirOf_bit c, face_corner])⟩
  · obtain ⟨h1, h2⟩ := Prod.mk.inj h
    rw [← dirOf_bit (class_corner hM hN q d), ← dirOf_bit (class_corner hM hN q d'), h1, h2]
  · simp only [mem_filter, mem_univ, true_and] at h
    obtain ⟨h1, rfl⟩ := h
    refine ⟨dirOf p b, ?_, ?_⟩
    · rw [mem_filter]; exact ⟨mem_univ _, by simpa [board, corner_face] using h1⟩
    · simp [board, corner_face, bit_dirOf]

omit hM hN [NeZero M] [NeZero N] in
theorem sum_dir (g : Dir → ℕ) : ∑ d, g d = g .N + g .E + g .S + g .W := by
  have : (univ : Finset Dir) = {.N, .E, .S, .W} := by decide
  rw [this]; simp [add_assoc]

theorem deg_eq (q : Square M N) : (board hM hN).deg q = 4 := by
  have := sum_room hM hN q (fun _ => True)
  simp only [true_and, ite_true, sum_dir] at this
  exact this

theorem markedDeg_corners (mark : Fin n → Bool) (s : AntIsing.State (Site M N) n) (q : Square M N) :
    (board hM hN).markedDeg (marked mark s) q = markedCorners mark s.1 q.1 := by
  rw [Board.markedDeg, sum_room hM hN q (· ∈ marked mark s), sum_dir]
  simp only [marked, mem_filter, mem_univ, true_and, corner, markedCorners]
  congr 1
  · congr 1
    · congr 1 <;> (split <;> simp_all)
    · split <;> simp_all
  · split <;> simp_all

/-- The two sectors agree. -/
theorem lift_sector (mark : Fin n → Bool) (O : Square M N) (s : AntIsing.State (Site M N) n) :
    InSector mark O (lift s) ↔ (board hM hN).charge mark s = {O} := by
  have c : EvenSite s.2.1 ↔ dirOf s.2.1 s.2.2 = .N ∨ dirOf s.2.1 s.2.2 = .S := class_dirOf _ _
  simp only [InSector, lift, c, true_and, Board.charge, Finset.ext_iff, mem_filter, mem_univ,
    mem_singleton, Subtype.forall, markedDeg_corners]
  refine forall₂_congr fun q hq => ?_
  simp only [board, Subtype.ext_iff]
  congr! 1

omit hM hN in
theorem InSector.pose {mark : Fin n → Bool} {O : Square M N} {t : State M N n}
    (h : InSector mark O t) : Class t.2.1 t.2.2 := h.1

/-- So the two probabilities agree. -/
theorem prob_eq (mark : Fin n → Bool) (O : Square M N) (P : State M N n → Prop)
    [DecidablePred fun s => P (lift s)] :
    prob mark O P = (board hM hN).prob mark O (fun s => P (lift s)) := by
  classical
  have key (Q : State M N n → Prop) : #{t : State M N n | InSector mark O t ∧ Q t}
      = #{s | (board hM hN).charge mark s = {O} ∧ Q (lift s)} := by
    symm
    refine card_bij (fun s _ => lift s) (fun s hs => ?_) (fun _ _ _ _ h => lift_injective h)
      (fun t ht => ?_)
    · simpa [lift_sector hM hN] using hs
    · simp only [mem_filter, mem_univ, true_and] at ht
      obtain ⟨s, rfl⟩ := lift_surj ht.1.pose
      exact ⟨s, by simpa [lift_sector hM hN] using ht, rfl⟩
  have all := key fun _ => True
  simp only [and_true] at all
  rw [prob, Board.prob, key P, all]
  congr!

/-! ## The two Ising models agree -/

theorem agree_eq (σ : Square M N → ℤˣ) : (board hM hN).agree σ = agree hM hN σ := by
  have e (p : Site M N) : EvenSite (p.1 + 1, p.2) ↔ ¬ EvenSite p := even_go hM hN p .E
  let j : Square M N ⊕ Square M N → Site M N :=
    Sum.elim (fun q => (southeast hM hN q).1) (fun q => (q.1.1 + 1, q.1.2))
  have hj : Function.Bijective j := by
    constructor
    · rintro (a | a) (b | b) h
      · simp only [j, Sum.elim_inl, southeast, Prod.mk.injEq, add_left_inj] at h
        exact congrArg _ (Subtype.ext (Prod.ext h.1 h.2))
      · exact absurd ((congrArg EvenSite h).mp (southeast hM hN a).2) (fun k => (e _).mp k b.2)
      · exact absurd ((congrArg EvenSite h).mpr (southeast hM hN b).2) (fun k => (e _).mp k a.2)
      · simp only [j, Sum.elim_inr, Prod.mk.injEq, add_left_inj] at h
        exact congrArg _ (Subtype.ext (Prod.ext h.1 h.2))
    · intro p
      by_cases hp : EvenSite p
      · refine ⟨.inl ⟨face p .S, even_face hM hN (by simp [Class, hp])⟩, ?_⟩
        simp [j, southeast, face]
      · refine ⟨.inr ⟨face p .E, even_face hM hN (by simp [Class, hp])⟩, ?_⟩
        simp [j, face]
  rw [Board.agree, ← Fintype.sum_bijective j hj _ _ (fun _ => rfl), Fintype.sum_sum_type, agree,
    ← sum_add_distrib]
  refine sum_congr rfl fun q _ => ?_
  have h1 : EvenSite (southeast hM hN q).1 := (southeast hM hN q).2
  have h2 : ¬ EvenSite (q.1.1 + 1, q.1.2) := fun k => (e _).mp k q.2
  have r1 : (board hM hN).room (j (.inl q), true) = southeast hM hN q := by
    apply Subtype.ext
    simp only [board, j, Sum.elim_inl, dirOf, h1, ite_true]; rfl
  have r2 : (board hM hN).room (j (.inl q), false) = q := by
    apply Subtype.ext
    simp only [board, j, Sum.elim_inl, dirOf, h1, ite_true]; simp [face, southeast]
  have r3 : (board hM hN).room (j (.inr q), true) = q := by
    apply Subtype.ext
    simp [board, j, dirOf, h2, face]
  have r4 : (board hM hN).room (j (.inr q), false) = northeast hM hN q := by
    apply Subtype.ext
    simp [board, j, dirOf, h2, face, northeast]
  rw [r1, r2, r3, r4]; ring

theorem corr_board (K : ℝ) (u v : Square M N) : (board hM hN).corr K u v = corr hM hN K u v := by
  simp only [Board.corr, corr, agree_eq]

/-! ## The torus law -/

section Main
variable {mark : Fin n → Bool} {K : ℝ}

theorem total (K : ℝ) (O : Square M N) :
    ∑ u, ((board hM hN).deg u : ℝ) * (board hM hN).corr K O u = 4 * ∑ u, corr hM hN K O u := by
  simp only [deg_eq, corr_board, mul_sum]; norm_num

/-- **The tracked square.** Count all states of the arrival class with charge `{O}` equally. Then the
square on the ant's right is `h` with probability `⟨σ_O σ_h⟩ / Σ_u ⟨σ_O σ_u⟩`, where
`tanh K = m / (n - m)`. -/
theorem square_law (hm : 2 * markCount mark < n)
    (hK : Real.tanh K = markCount mark / (n - markCount mark)) (O h : Square M N) :
    prob mark O (fun s => face s.2.1 s.2.2 = h.1) = corr hM hN K O h / ∑ u, corr hM hN K O u := by
  have := room_law (board hM hN) hm hK O h
  rw [total, deg_eq, corr_board, Nat.cast_ofNat, mul_div_mul_left _ _ (by norm_num)] at this
  rw [← this, prob_eq hM hN]
  congr! 2 with s
  simp [board, lift, Subtype.ext_iff]

/-- **The pose.** The four corners of the tracked square are equally likely. -/
theorem pose_law (hm : 2 * markCount mark < n)
    (hK : Real.tanh K = markCount mark / (n - markCount mark)) (O h : Square M N) (d : Dir) :
    prob mark O (fun s => s.2 = (corner h.1 d, d))
      = corr hM hN K O h / (4 * ∑ u, corr hM hN K O u) := by
  have c := class_corner hM hN h d
  have := side_law (board hM hN) hm hK O (corner h.1 d, bit d)
  have r : (board hM hN).room (corner h.1 d, bit d) = h :=
    Subtype.ext (by simp [board, dirOf_bit c, face_corner])
  rw [total, r, corr_board] at this
  rw [← this, prob_eq hM hN]
  congr! 2 with s
  obtain ⟨f, p, b⟩ := s
  simp only [lift, Prod.mk.injEq]
  constructor
  · rintro ⟨rfl, k⟩; exact ⟨rfl, by rw [← k, bit_dirOf]⟩
  · rintro ⟨rfl, rfl⟩; exact ⟨rfl, dirOf_bit c⟩

/-- **The site.** If the tracked squares `h` and `j` meet at site `p`, on the right of an ant that
arrives there with heading `d` or its opposite, the ant is at `p` with probability
`(⟨σ_O σ_h⟩ + ⟨σ_O σ_j⟩) / (4 Σ_u ⟨σ_O σ_u⟩)`. -/
theorem site_law (hm : 2 * markCount mark < n)
    (hK : Real.tanh K = markCount mark / (n - markCount mark)) (O h j : Square M N)
    (p : Site M N) (d : Dir) (hh : h.1 = face p d) (hj : j.1 = face p (right (right d))) :
    prob mark O (fun s => s.2.1 = p)
      = (corr hM hN K O h + corr hM hN K O j) / (4 * ∑ u, corr hM hN K O u) := by
  have c : Class p d := by
    have := class_corner hM hN h d
    rwa [hh, corner_face] at this
  have c' : Class p (right (right d)) := by
    have := class_corner hM hN j (right (right d))
    rwa [hj, corner_face] at this
  have rh : (board hM hN).room (p, bit d) = h :=
    Subtype.ext (by simp [board, dirOf_bit c, hh])
  have rj : (board hM hN).room (p, bit (right (right d))) = j :=
    Subtype.ext (by simp [board, dirOf_bit c', hj])
  have := door_law (board hM hN) hm hK O p
  rw [total] at this
  have s : (board hM hN).corr K O ((board hM hN).room (p, true))
      + (board hM hN).corr K O ((board hM hN).room (p, false))
      = corr hM hN K O h + corr hM hN K O j := by
    rw [← rh, ← rj, ← corr_board, ← corr_board]
    cases d <;> first | rfl | exact add_comm _ _
  rw [← s, ← this, prob_eq hM hN]
  rfl

/-- **Marks.** Two states of the sector: the probabilities of what is visible in them (which sites are
marked, the ant's site and its heading) are in the ratio of `w ^ (number of marked sites)`, with
`w = m / (n - m)`. The pose has no other influence. -/
theorem marks_ratio (hm : 2 * markCount mark < n) (O : Square M N) {s t : State M N n}
    (hs : InSector mark O s) (ht : InSector mark O t) :
    prob mark O (fun r => (∀ p, mark (r.1 p) = mark (s.1 p)) ∧ r.2 = s.2)
        * (markCount mark / (n - markCount mark) : ℝ) ^ #{p | mark (t.1 p) = true}
      = prob mark O (fun r => (∀ p, mark (r.1 p) = mark (t.1 p)) ∧ r.2 = t.2)
        * (markCount mark / (n - markCount mark) : ℝ) ^ #{p | mark (s.1 p) = true} := by
  classical
  have key {s : State M N n} (hs : InSector mark O s) :
      prob mark O (fun r => (∀ p, mark (r.1 p) = mark (s.1 p)) ∧ r.2 = s.2)
        = (markCount mark / (n - markCount mark) : ℝ) ^ #{p | mark (s.1 p) = true}
          / ∑ c, (board hM hN).Z (markCount mark / (n - markCount mark)) O
              ((board hM hN).room c) := by
    obtain ⟨s, rfl⟩ := lift_surj hs.pose
    rw [lift_sector hM hN, charge_iff] at hs
    rw [show #{p | mark ((lift s).1 p) = true} = #(marked mark s) from rfl,
      ← marks_law (board hM hN) hm O hs, prob_eq hM hN]
    congr! 2 with r
    refine and_congr ?_ ?_
    · simp only [lift, marked, Finset.ext_iff, mem_filter, mem_univ, true_and]
      exact forall_congr' fun p => Bool.eq_iff_iff
    · constructor
      · intro h
        have : lift (s.1, r.2) = lift s := by
          simp only [lift] at h ⊢; rw [← h]
        have := lift_injective this
        exact (Prod.mk.inj this).2
      · intro h; simp only [lift, h]
  rw [key hs, key ht]; ring

omit hM hN in
/-- **Phases.** Given what is visible in a state `s`, the phases at different sites are independent
and uniform within their class: the number of ways to meet any demands `g p` is a product over
sites. -/
theorem phases (s : State M N n) (g : Site M N → Finset (Fin n)) :
    #{f : Site M N → Fin n | (∀ p, mark (f p) = mark (s.1 p)) ∧ ∀ p, f p ∈ g p}
      = ∏ p, #{k ∈ g p | mark k = mark (s.1 p)} := by
  have := card_phases mark ({p | mark (s.1 p) = true} : Finset (Site M N)) g
  simp only [mem_filter, mem_univ, true_and, Bool.decide_eq_true] at this
  rw [← this]
  congr! 4 with f
  exact Bool.eq_iff_iff

/-- **Equal counting is a steady law.** One move permutes the states of the sector. -/
theorem steady [NeZero n] {word : Fin n → Bool} (h : Fits mark word) (O : Square M N) :
    Set.BijOn (move word) {s : State M N n | InSector mark O s} {s | InSector mark O s} := by
  have b := AntIsing.steady (board hM hN) h O
  have im : {s : State M N n | InSector mark O s}
      = lift '' {s | (board hM hN).charge mark s = {O}} := by
    ext t
    constructor
    · intro ht
      obtain ⟨s, rfl⟩ := lift_surj ht.pose
      exact ⟨s, (lift_sector hM hN mark O s).mp ht, rfl⟩
    · rintro ⟨s, hs, rfl⟩; exact (lift_sector hM hN mark O s).mpr hs
  rw [im]
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact ⟨_, b.mapsTo hs, lift_move hM hN word s⟩
  · rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ e
    rw [← lift_move hM hN, ← lift_move hM hN] at e
    rw [b.injOn hs ht (lift_injective e)]
  · rintro _ ⟨t, ht, rfl⟩
    obtain ⟨s, hs, rfl⟩ := b.surjOn ht
    exact ⟨_, ⟨s, hs, rfl⟩, (lift_move hM hN word s).symm⟩

omit hM hN in
/-- The blank start, facing north at the origin, is in the sector with `O` the square on its right. -/
theorem blank_sector {k : Fin n} (hk : mark k = false) :
    InSector mark (home : Square M N) (fun _ => k, (0, 0), .N) := by
  refine ⟨by simp [EvenSite], fun q _ => ?_⟩
  by_cases h : q = (0, 0) <;> simp [markedCorners, hk, face, home, h]

/-- Every tracked square `O` has states of charge `{O}`, so none of the laws is empty. -/
theorem exists_state (hm : 2 * markCount mark < n) (O : Square M N) :
    ∃ s : State M N n, InSector mark O s := by
  obtain ⟨s, hs⟩ := AntIsing.exists_state (board hM hN) hm (O := O) (by rw [deg_eq]; norm_num)
  exact ⟨lift s, (lift_sector hM hN mark O s).mpr hs⟩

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
  have fits : Fits mark word := by
    rcases hmark with rfl | rfl
    · exact parityMark_fits word even
    · exact (parityMark_fits word even).compl
  exact ⟨steady hM hN fits O, square_law hM hN hm hK O,
    fun p d h j hh hj => site_law hM hN hm hK O h j p d hh hj⟩

end Main

end Even

/-! ## RRRLL -/

theorem rrrll_mark : parityMark rrrll = ![false, false, false, false, true] := by decide

theorem rrrll_coupling : Real.tanh (Real.log (5 / 3) / 2) = 1 / 4 := by
  have := coupling (m := 1) (n := 5) (by norm_num)
  norm_num at this ⊢; exact this

/-- For `RRRLL` the coupling is `log (5/3) / 2`, that is `tanh K = 1/4`. -/
theorem rrrll_square_law (hM : 2 ∣ M) (hN : 2 ∣ N) (O h : Square M N) :
    prob (parityMark rrrll) O (fun s => face s.2.1 s.2.2 = h.1)
      = corr hM hN (Real.log (5 / 3) / 2) O h / ∑ u, corr hM hN (Real.log (5 / 3) / 2) O u := by
  have c : markCount (parityMark rrrll) = 1 := by decide
  refine square_law hM hN (by rw [c]; norm_num) ?_ O h
  rw [c, rrrll_coupling]; norm_num

end AntIsing.Torus
