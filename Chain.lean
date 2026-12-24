module

public import Model
@[expose] public section

/-! # Laws of the ant and the random chain

How one move looks from outside, the forced predecessor, and the balance equation for the random
chain. -/

set_option autoImplicit false

open Finset

namespace AntIsing.Sampling

open Torus

variable {M N a : ℕ}

/-! ## One move seen from outside -/

/-- The heading after reading phase `k`. -/
def turn (k : Fin (a + 2)) (d : Dir) : Dir := if k.val < a then right d else left d

theorem move_eq (s : State M N a) : move s =
    (Function.update s.1 s.2.1 (s.1 s.2.1 + 1),
      go s.2.1 (turn (s.1 s.2.1) s.2.2), turn (s.1 s.2.1) s.2.2) := by
  have h : Torus.turn (word a) (s.1 s.2.1) s.2.2 = turn (s.1 s.2.1) s.2.2 := by
    by_cases c : (s.1 s.2.1).val < a
    · simp [Torus.turn, turn, word, c]
    · simp [Torus.turn, turn, word, c, not_lt.mp c]
  rw [move, Torus.move, h]

theorem right_inj {d e : Dir} (h : right d = right e) : d = e := by cases d <;> cases e <;> simp_all [right]
theorem left_inj {d e : Dir} (h : left d = left e) : d = e := by cases d <;> cases e <;> simp_all [left]

theorem go_inj {p q : Site M N} {d : Dir} (h : go p d = go q d) : p = q := by
  cases d <;> simpa [go, Prod.ext_iff] using h

theorem visible_mark (s : State M N a) (p : Site M N) : (visible s).1 p = true ↔ (s.1 p).val = a + 1 := by
  simp [visible, Fin.ext_iff]

theorem unmarked_iff (s : State M N a) : Unmarked (visible s) ↔ (s.1 s.2.1).val ≤ a := by
  have := visible_mark s s.2.1
  have b := (s.1 s.2.1).isLt
  have e : (visible s).2.1 = s.2.1 := rfl
  unfold Unmarked
  rw [e, ← Bool.not_eq_true, this]; omega

/-- A move adds a mark exactly when the site was unmarked and the ant turns left. -/
theorem adds_iff (s : State M N a) :
    Adds s ↔ Unmarked (visible s) ∧ turn (s.1 s.2.1) s.2.2 = left s.2.2 := by
  rw [unmarked_iff]
  unfold Adds turn
  by_cases h : (s.1 s.2.1).val < a
  · simp only [h, ite_true]
    cases s.2.2 <;> simp [right, left] <;> omega
  · simp only [h, ite_false]; simp; omega

theorem succ_val (k : Fin (a + 2)) : (k + 1).val = if k.val = a + 1 then 0 else k.val + 1 := by
  rw [Fin.val_add_one]; simp [Fin.ext_iff]

theorem visible_update (s : State M N a) (b : Bool)
    (h : decide (s.1 s.2.1 + 1 = Fin.last (a + 1)) = b) :
    (visible (move s)).1 = Function.update (visible s).1 s.2.1 b := by
  funext q
  by_cases hq : q = s.2.1
  · subst hq; simpa [visible, move_eq] using h
  · simp [visible, move_eq, hq]

theorem visible_scan (s : State M N a) (h : (s.1 s.2.1).val < a) : visible (move s) = scan (visible s) := by
  have u := (unmarked_iff s).mpr h.le
  refine Prod.ext ?_ ?_
  · rw [visible_update s false (by simp [Fin.ext_iff, succ_val]; split <;> omega)]
    exact (Function.update_eq_self_iff).mpr u.symm
  · simp [visible, move_eq, scan, turn, h]

theorem visible_cross (s : State M N a) (h : ¬ (s.1 s.2.1).val < a) :
    visible (move s) = cross (visible s) := by
  have b := (s.1 s.2.1).isLt
  refine Prod.ext ?_ ?_
  · refine visible_update s _ ?_
    have m := visible_mark s s.2.1
    have e : (visible s).2.1 = s.2.1 := rfl
    rw [Bool.eq_iff_iff, Bool.not_eq_true', ← Bool.not_eq_true, e, m, decide_eq_true_iff, Fin.ext_iff,
      succ_val, Fin.val_last]
    split <;> omega
  · simp [visible, move_eq, cross, turn, h]

theorem cross_inj {X Y : Visible M N} (h : cross X = cross Y) : X = Y := by
  obtain ⟨A, p, d⟩ := X
  obtain ⟨B, q, e⟩ := Y
  simp only [cross, Prod.mk.injEq] at h
  obtain ⟨hA, hp, hd⟩ := h
  obtain rfl := left_inj hd
  obtain rfl := go_inj hp
  simp only [Prod.mk.injEq, and_true]
  funext r
  have := congrFun hA r
  by_cases hr : r = p
  · subst hr; simpa using this
  · simpa [hr] using this

theorem scan_ne_cross {X Y : Visible M N} (hX : Unmarked X) (hY : Unmarked Y) : scan X ≠ cross Y := by
  obtain ⟨A, p, d⟩ := X
  obtain ⟨B, q, e⟩ := Y
  intro h
  simp only [scan, cross, Prod.mk.injEq] at h
  obtain ⟨hA, hp, hd⟩ := h
  rw [hd] at hp
  obtain rfl := go_inj hp
  simp only [Unmarked] at hX hY
  rw [hA] at hX
  simp [hY] at hX

/-- The forced predecessor. The visible state after adding at `X` can only be reached by adding
at `X`. -/
theorem predecessor {X : Visible M N} (hX : Unmarked X) (s : State M N a) :
    visible (move s) = cross X ↔ visible s = X ∧ Adds s := by
  constructor
  · intro h
    by_cases hs : (s.1 s.2.1).val < a
    · rw [visible_scan s hs] at h
      exact absurd h (scan_ne_cross ((unmarked_iff s).mpr hs.le) hX)
    · rw [visible_cross s hs] at h
      have e := cross_inj h
      rw [← e, unmarked_iff] at hX
      exact ⟨e, le_antisymm hX (not_lt.mp hs)⟩
  · rintro ⟨rfl, h⟩
    exact visible_cross s (by unfold Adds at h; omega)

theorem move_injective : Function.Injective (move : State M N a → State M N a) := by
  rintro ⟨f, p, d⟩ ⟨g, q, e⟩ h
  simp only [move_eq, Prod.mk.injEq] at h
  obtain ⟨hf, hp, hd⟩ := h
  rw [hd] at hp
  obtain rfl := go_inj hp
  have k : f p = g p := by simpa using congrFun hf p
  rw [k] at hd
  have hd' : d = e := by
    unfold turn at hd; split at hd
    · exact right_inj hd
    · exact left_inj hd
  simp only [Prod.mk.injEq, hd', and_true]
  funext r
  by_cases hr : r = p
  · rw [hr, k]
  · simpa [hr] using congrFun hf r

/-! ## Sums over states -/

/-- The expected value of `g` after one step of the random chain. -/
noncomputable def expect (a : ℕ) (g : Visible M N → ℝ) (X : Visible M N) : ℝ :=
  if Unmarked X then 1 / (a + 1) * g (cross X) + (1 - 1 / (a + 1)) * g (scan X) else g (cross X)

variable [NeZero M] [NeZero N]

theorem sum_visible (ν : State M N a → ℝ) (g : Visible M N → ℝ) :
    ∑ X, visibleLaw ν X * g X = ∑ s, ν s * g (visible s) := by
  rw [← sum_fiberwise univ visible (fun s => ν s * g (visible s))]
  refine sum_congr rfl fun X _ => ?_
  rw [visibleLaw, sum_mul]
  exact sum_congr rfl fun s hs => by rw [(mem_filter.mp hs).2]

theorem StationaryLaw.sum_move {ν : State M N a → ℝ} (h : StationaryLaw ν) (g : State M N a → ℝ) :
    ∑ s, ν s * g (move s) = ∑ s, ν s * g s := by
  classical
  rw [← sum_fiberwise univ move (fun s => ν s * g (move s))]
  refine sum_congr rfl fun t _ => ?_
  have := h.invariant t
  calc _ = ∑ s with move s = t, ν s * g t :=
        sum_congr rfl fun s hs => by rw [(mem_filter.mp hs).2]
    _ = _ := by rw [← sum_mul]; congr 1

theorem visibleLaw_nonneg {ν : State M N a → ℝ} (h : StationaryLaw ν) (X : Visible M N) :
    0 ≤ visibleLaw ν X := sum_nonneg fun s _ => h.nonneg s

theorem visibleLaw_sector {ν : State M N a → ℝ} (h : StationaryLaw ν) {X : Visible M N}
    (hX : ¬ InSector X) : visibleLaw ν X = 0 := by
  refine sum_eq_zero fun s hs => ?_
  by_contra n
  exact hX ((mem_filter.mp hs).2 ▸ h.sector s n)

theorem visibleLaw_total {ν : State M N a → ℝ} (h : StationaryLaw ν) : ∑ X, visibleLaw ν X = 1 := by
  have := sum_visible ν (fun _ => 1)
  simpa [h.total] using this

/-- Mass of the states seen as `X` whose coming move adds a mark. -/
def addMass (ν : State M N a → ℝ) (X : Visible M N) : ℝ := ∑ s with visible s = X ∧ Adds s, ν s

/-- All mass arriving at `cross X` comes from additions at `X`. -/
theorem StationaryLaw.addMass_eq {ν : State M N a → ℝ} (h : StationaryLaw ν) {X : Visible M N}
    (hX : Unmarked X) : addMass ν X = visibleLaw ν (cross X) := by
  classical
  have := h.sum_move (fun s => if visible s = cross X then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero, predecessor hX] at this
  rw [← sum_filter, ← sum_filter] at this
  exact this

/-- If marks are added at rate `1/(a+1)` in every visible situation, the visible law is stationary
for the random chain. -/
theorem StationaryLaw.balance {ν : State M N a → ℝ} (h : StationaryLaw ν)
    (rate : ∀ X, Unmarked X → addMass ν X = 1 / (a + 1) * visibleLaw ν X)
    (g : Visible M N → ℝ) :
    ∑ X, visibleLaw ν X * expect a g X = ∑ X, visibleLaw ν X * g X := by
  let B : Visible M N → ℝ := fun X => if Unmarked X then g (scan X) else g (cross X)
  let D : Visible M N → ℝ := fun X => g (cross X) - g (scan X)
  have one (s : State M N a) :
      g (visible (move s)) = B (visible s) + (if Adds s then D (visible s) else 0) := by
    have u := unmarked_iff s
    by_cases hs : (s.1 s.2.1).val < a
    · have n : ¬ Adds s := by unfold Adds; omega
      simp [B, visible_scan s hs, u.mpr hs.le, n]
    · rw [visible_cross s hs]
      by_cases k : Adds s
      · have : Unmarked (visible s) := ((adds_iff s).mp k).1
        simp [B, D, k, this]
      · have : ¬ Unmarked (visible s) := by rw [u]; unfold Adds at k; omega
        simp [B, k, this]
  have adds : ∑ s, ν s * (if Adds s then D (visible s) else 0) = ∑ X, addMass ν X * D X := by
    rw [← sum_fiberwise univ visible]
    refine sum_congr rfl fun X _ => ?_
    rw [addMass, sum_mul, ← filter_filter, sum_filter (p := fun s => Adds s)]
    refine sum_congr rfl fun s hs => ?_
    rw [(mem_filter.mp hs).2]; split <;> simp
  have marked (X : Visible M N) (hX : ¬ Unmarked X) : addMass ν X = 0 := by
    refine sum_eq_zero fun s hs => ?_
    obtain ⟨rfl, k⟩ := (mem_filter.mp hs).2
    exact absurd ((adds_iff s).mp k).1 hX
  rw [sum_visible ν g, ← h.sum_move (fun s => g (visible s))]
  simp only [one, mul_add, sum_add_distrib]
  rw [adds, ← sum_visible ν B, ← sum_add_distrib]
  refine sum_congr rfl fun X _ => ?_
  by_cases hX : Unmarked X
  · rw [rate X hX]; simp only [expect, B, D, hX, ite_true]; ring
  · rw [marked X hX]; simp only [expect, B, hX, ite_false]; ring

end AntIsing.Sampling
