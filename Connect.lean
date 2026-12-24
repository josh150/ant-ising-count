module

public import Model
public import Mathlib.LinearAlgebra.Quotient.Basic
@[expose] public section

/-! # Every state of the sector is joined to the blank one

Links may be used in both directions. Marks are treated as vectors over `ZMod 2`. The changes of marks
that can be made by a closed tour from home form a subspace `K`. Modulo `K`, the edge at a site is the
sum of two labels of faces, so a set of marks is the sum of the labels of its odd faces. -/

set_option autoImplicit false

open Finset Relation

namespace AntIsing.Sampling

open Torus

variable {M N : ℕ}

/-- The empty board with the ant at the origin facing north. -/
def blankV : Visible M N := (fun _ => false, (0, 0), .N)

/-! ## Parity of sites -/

theorem evenSite_iff (hM : 2 ∣ M) (hN : 2 ∣ N) [NeZero M] [NeZero N] (p : Site M N) :
    EvenSite p ↔ ZMod.castHom hM (ZMod 2) p.1 + ZMod.castHom hN (ZMod 2) p.2 = 0 := by
  have e : ((p.1.val + p.2.val : ℕ) : ZMod 2)
      = ZMod.castHom hM (ZMod 2) p.1 + ZMod.castHom hN (ZMod 2) p.2 := by
    rw [Nat.cast_add, ZMod.natCast_val, ZMod.natCast_val]; rfl
  rw [← e, ZMod.natCast_eq_zero_iff, EvenSite, Nat.dvd_iff_mod_eq_zero]

section Parity
variable (hM : 2 ∣ M) (hN : 2 ∣ N) [NeZero M] [NeZero N]
include hM hN

theorem even_east (x : ZMod M) (y : ZMod N) : EvenSite (x + 1, y) ↔ ¬ EvenSite (x, y) := by
  simp only [evenSite_iff hM hN, map_add, map_one]
  generalize ZMod.castHom hM (ZMod 2) x = u
  generalize ZMod.castHom hN (ZMod 2) y = v
  revert u v; decide
theorem even_west (x : ZMod M) (y : ZMod N) : EvenSite (x - 1, y) ↔ ¬ EvenSite (x, y) := by
  have := even_east hM hN (x - 1) y
  rw [sub_add_cancel] at this; tauto
theorem even_south (x : ZMod M) (y : ZMod N) : EvenSite (x, y + 1) ↔ ¬ EvenSite (x, y) := by
  simp only [evenSite_iff hM hN, map_add, map_one]
  generalize ZMod.castHom hM (ZMod 2) x = u
  generalize ZMod.castHom hN (ZMod 2) y = v
  revert u v; decide
theorem even_north (x : ZMod M) (y : ZMod N) : EvenSite (x, y - 1) ↔ ¬ EvenSite (x, y) := by
  have := even_south hM hN x (y - 1)
  rw [sub_add_cancel] at this; tauto

end Parity

theorem even_zero : EvenSite ((0, 0) : Site M N) := by simp [EvenSite]

/-! ## Marks as vectors -/

abbrev Bits (M N : ℕ) := Site M N → ZMod 2

def bits (B : Bits M N) : Site M N → Bool := fun p => decide (B p = 1)
def toBits (A : Site M N → Bool) : Bits M N := fun p => if A p then 1 else 0

theorem bits_toBits (A : Site M N → Bool) : bits (toBits A) = A := by
  funext p; cases h : A p <;> simp [bits, toBits, h]

theorem bits_flip (B : Bits M N) (p : Site M N) :
    bits (B + Pi.single p 1) = Function.update (bits B) p (!bits B p) := by
  funext q
  by_cases h : q = p
  · subst h
    simp only [bits, Pi.add_apply, Pi.single_eq_same, Function.update_self]
    generalize B q = z; revert z; decide
  · simp [bits, h]

theorem toBits_flip (A : Site M N → Bool) (p : Site M N) :
    toBits (Function.update A p (!A p)) = toBits A + Pi.single p 1 := by
  funext q
  by_cases h : q = p
  · subst h
    simp only [toBits, Pi.add_apply, Pi.single_eq_same, Function.update_self]
    cases A q <;> decide
  · simp [toBits, h]

/-- Degree of a face modulo two. -/
def deg2 (B : Bits M N) (q : Site M N) : ZMod 2 :=
  B q + B (q.1 + 1, q.2) + B (q.1 + 1, q.2 + 1) + B (q.1, q.2 + 1)

theorem degree_odd (A : Site M N → Bool) (q : Site M N) :
    degree A q % 2 = 1 ↔ deg2 (toBits A) q = 1 := by
  simp only [degree, deg2, toBits]
  cases A q <;> cases A (q.1 + 1, q.2) <;> cases A (q.1 + 1, q.2 + 1) <;> cases A (q.1, q.2 + 1) <;>
    decide

/-! ## The sector is closed in both directions -/

theorem face_scan (p : Site M N) (d : Dir) : face (go p (right d)) (right d) = face p d := by
  cases d <;> simp [face, go, right]

section Sector
variable (hM : 2 ∣ M) (hN : 2 ∣ N) [NeZero M] [NeZero N]
include hM hN

theorem even_go (p : Site M N) (d : Dir) : EvenSite (go p d) ↔ ¬ EvenSite p := by
  cases d
  · exact even_north hM hN _ _
  · exact even_east hM hN _ _
  · exact even_south hM hN _ _
  · exact even_west hM hN _ _

theorem sector_scan (X : Visible M N) : InSector (scan X) ↔ InSector X := by
  obtain ⟨A, p, d⟩ := X
  simp only [InSector, scan, face_scan, even_go hM hN]
  refine and_congr ?_ Iff.rfl
  cases d <;> simp [right]

theorem deg2_single (p : Site M N) (d : Dir) (hd : EvenSite p ↔ d = .N ∨ d = .S)
    (q : Site M N) (hq : EvenSite q) :
    deg2 (Pi.single p 1) q
      = (if q = face p d then 1 else 0) + (if q = face (go p (left d)) (left d) then 1 else 0) := by
  obtain ⟨x, y⟩ := p
  obtain ⟨u, v⟩ := q
  have e1 := even_east hM hN u v
  have e2 := even_south hM hN u v
  have e3 := even_south hM hN (u + 1) v
  by_cases hp : EvenSite (x, y)
  · have n1 : ((u + 1, v) : Site M N) ≠ (x, y) := fun h => by rw [h] at e1; tauto
    have n2 : ((u, v + 1) : Site M N) ≠ (x, y) := fun h => by rw [h] at e2; tauto
    simp only [deg2, Pi.single_apply, n1, n2, ite_false]
    cases d <;> simp [face, go, left, eq_sub_iff_add_eq] at hd ⊢ <;>
      first | exact absurd hp hd | ring
  · have n1 : ((u, v) : Site M N) ≠ (x, y) := fun h => by rw [h] at hq; tauto
    have n2 : ((u + 1, v + 1) : Site M N) ≠ (x, y) := fun h => by rw [h] at e3; tauto
    simp only [deg2, Pi.single_apply, n1, n2, ite_false]
    cases d <;> simp [face, go, left, eq_sub_iff_add_eq] at hd ⊢ <;>
      first | exact absurd hd hp | ring

omit hM hN [NeZero M] [NeZero N] in
theorem parity_bit (z : ZMod 2) (P Q R : Prop) [Decidable P] [Decidable Q] :
    (z + ((if P then 1 else 0) + (if Q then 1 else 0)) = 1 ↔ ¬(R ↔ Q)) ↔ (z = 1 ↔ ¬(R ↔ P)) := by
  by_cases h1 : P <;> by_cases h2 : Q <;> by_cases h3 : R <;>
    simp only [h1, h2, h3, ite_true, ite_false] <;> clear h1 h2 h3 <;> revert z <;> decide

theorem sector_cross (X : Visible M N) : InSector (cross X) ↔ InSector X := by
  obtain ⟨A, p, d⟩ := X
  have c : (EvenSite (go p (left d)) ↔ left d = .N ∨ left d = .S) ↔
      (EvenSite p ↔ d = .N ∨ d = .S) := by
    rw [even_go hM hN]; cases d <;> simp [left]
  simp only [InSector, cross, c]
  refine and_congr_right fun hd => forall_congr' fun q => imp_congr_right fun hq => ?_
  have e : deg2 (toBits A + Pi.single p 1) q = deg2 (toBits A) q + deg2 (Pi.single p 1) q := by
    simp only [deg2, Pi.add_apply]; ring
  rw [degree_odd, degree_odd, toBits_flip, e, deg2_single hM hN p d hd q hq]
  exact parity_bit _ _ _ _

end Sector

theorem sector_blank : InSector (blankV : Visible M N) := by
  refine ⟨by simp [blankV, even_zero], fun q _ => ?_⟩
  simp [blankV, degree, face]

/-! ## Connection -/

/-- One scan or one crossing, whether or not the site is marked. -/
def Link (X Y : Visible M N) : Prop := Y = scan X ∨ Y = cross X

def home : Site M N × Dir := ((0, 0), .N)

/-- From any marks at home there is a tour to the pose `x` that changes the marks by `t`. -/
def Tour (t : Bits M N) (x : Site M N × Dir) : Prop :=
  ∀ B : Bits M N, EqvGen Link (bits B, home) (bits (B + t), x)

theorem Tour.scan {t : Bits M N} {p : Site M N} {d : Dir} :
    Tour t (p, d) ↔ Tour t (go p (right d), right d) := by
  have l (B : Bits M N) : EqvGen Link (bits (B + t), p, d) (bits (B + t), go p (right d), right d) :=
    .rel _ _ (.inl rfl)
  exact ⟨fun h B => (h B).trans _ _ _ (l B), fun h B => (h B).trans _ _ _ ((l B).symm _ _)⟩

theorem Tour.cross {t : Bits M N} {p : Site M N} {d : Dir} :
    Tour t (p, d) ↔ Tour (t + Pi.single p 1) (go p (left d), left d) := by
  have l (B : Bits M N) : EqvGen Link (bits (B + t), p, d)
      (bits (B + (t + Pi.single p 1)), go p (left d), left d) :=
    .rel _ _ (.inr (by rw [← add_assoc, bits_flip]; rfl))
  exact ⟨fun h B => (h B).trans _ _ _ (l B), fun h B => (h B).trans _ _ _ ((l B).symm _ _)⟩

/-- Changes of marks made by closed tours from home. -/
def K (M N : ℕ) : Submodule (ZMod 2) (Bits M N) where
  carrier := {t | Tour t home}
  zero_mem' := fun B => by rw [add_zero]; exact .refl _
  add_mem' := fun {s t} hs ht B => by
    rw [← add_assoc]; exact (hs B).trans _ _ _ (ht (B + s))
  smul_mem' := fun c t ht => by
    have : c = 0 ∨ c = 1 := by revert c; decide
    rcases this with rfl | rfl
    · rw [zero_smul]; intro B; rw [add_zero]; exact .refl _
    · rwa [one_smul]

theorem add_self_bits {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (v : V) : v + v = 0 := by
  have : v + v = ((1 + 1 : ZMod 2)) • v := by rw [add_smul, one_smul]
  rw [this, show (1 + 1 : ZMod 2) = 0 from rfl, zero_smul]

/-- Two tours to the same pose agree modulo `K`. -/
theorem Tour.unique {s t : Bits M N} {x : Site M N × Dir} (hs : Tour s x) (ht : Tour t x) :
    (K M N).mkQ s = (K M N).mkQ t := by
  rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  intro B
  have h := ht (B + (s - t))
  rw [show B + (s - t) + t = B + s by abel] at h
  exact (hs B).trans _ _ _ (h.symm _ _)

def Good (x : Site M N × Dir) : Prop := ∃ t, Tour t x

theorem good_scan {p : Site M N} {d : Dir} : Good (p, d) ↔ Good (go p (right d), right d) :=
  exists_congr fun _ => Tour.scan

theorem good_cross {p : Site M N} {d : Dir} : Good (p, d) ↔ Good (go p (left d), left d) :=
  ⟨fun ⟨t, h⟩ => ⟨_, Tour.cross.mp h⟩, fun ⟨t, h⟩ => ⟨t - Pi.single p 1, Tour.cross.mpr (by
    rwa [sub_add_cancel])⟩⟩

theorem good_ne (x : ZMod M) (y : ZMod N) : Good ((x, y), .N) ↔ Good ((x + 1, y - 1), .N) := by
  rw [good_scan, good_cross]; rfl
theorem good_nw (x : ZMod M) (y : ZMod N) : Good ((x, y), .N) ↔ Good ((x - 1, y - 1), .N) := by
  rw [good_cross, good_scan]; rfl

theorem good_diag (i j : ℤ) : Good ((((i - j : ℤ) : ZMod M), ((-i - j : ℤ) : ZMod N)), .N) := by
  have base : Good ((((0 - 0 : ℤ) : ZMod M), ((-0 - 0 : ℤ) : ZMod N)), .N) :=
    ⟨0, fun B => by rw [add_zero]; simpa [home] using EqvGen.refl _⟩
  have row (i : ℤ) : Good ((((i - 0 : ℤ) : ZMod M), ((-i - 0 : ℤ) : ZMod N)), .N) := by
    induction i using Int.induction_on with
    | zero => exact base
    | succ i ih => rw [good_ne] at ih; convert ih using 4 <;> push_cast <;> ring
    | pred i ih => rw [good_ne]; convert ih using 4 <;> push_cast <;> ring
  induction j using Int.induction_on with
  | zero => exact row i
  | succ j ih => rw [good_nw] at ih; convert ih using 4 <;> push_cast <;> ring
  | pred j ih => rw [good_nw]; convert ih using 4 <;> push_cast <;> ring

section Span
variable [NeZero M] [NeZero N]

theorem good_even (p : Site M N) (h : EvenSite p) : Good (p, .N) := by
  obtain ⟨x, y⟩ := p
  change (x.val + y.val) % 2 = 0 at h
  have := good_diag (M := M) (N := N)
    (((x.val : ℤ) - y.val) / 2) ((-(x.val : ℤ) - y.val) / 2)
  rw [show ((x.val : ℤ) - y.val) / 2 - (-(x.val : ℤ) - y.val) / 2 = x.val by omega,
    show -(((x.val : ℤ) - y.val) / 2) - (-(x.val : ℤ) - y.val) / 2 = y.val by omega] at this
  simpa using this

open scoped Classical in
/-- Label of a face: the change made by some tour to it, modulo `K`. Odd faces get zero. -/
noncomputable def label (q : Site M N) : Bits M N ⧸ K M N :=
  if h : EvenSite q then (K M N).mkQ (good_even q h).choose else 0

theorem label_eq {q : Site M N} (h : EvenSite q) {t : Bits M N} (ht : Tour t (q, .N)) :
    label q = (K M N).mkQ t := by
  rw [label, dite_eq_left h]; exact (good_even q h).choose_spec.unique ht

variable (hM : 2 ∣ M) (hN : 2 ∣ N)
include hM hN

theorem edge_label (p : Site M N) :
    (K M N).mkQ (Pi.single p 1) = label p + label (p.1 - 1, p.2) + label (p.1 - 1, p.2 - 1)
      + label (p.1, p.2 - 1) := by
  obtain ⟨x, y⟩ := p
  have e1 := even_west hM hN x y
  have e2 := even_north hM hN x y
  have e3 := even_north hM hN (x - 1) y
  by_cases hp : EvenSite (x, y)
  · obtain ⟨t, ht⟩ := good_even _ hp
    have h' : Tour (t + Pi.single (x, y) 1) ((x - 1, y - 1), .N) :=
      Tour.scan.mp (Tour.cross.mp ht)
    rw [label_eq hp ht, label_eq (by tauto) h']
    simp only [label, dite_eq_right (show ¬ EvenSite (x - 1, y) by tauto),
      dite_eq_right (show ¬ EvenSite (x, y - 1) by tauto), map_add, add_zero]
    rw [← add_assoc, add_self_bits, zero_add]
  · have hq : EvenSite (x - 1, y) := by tauto
    obtain ⟨t, ht⟩ := good_even _ hq
    have h' : Tour (t + Pi.single (x, y) 1) ((x, y - 1), .N) := by
      have := Tour.cross.mp (Tour.scan.mp ht)
      simpa [go, right, left] using this
    rw [label_eq hq ht, label_eq (by tauto) h']
    simp only [label, dite_eq_right hp, dite_eq_right (show ¬ EvenSite (x - 1, y - 1) by tauto), map_add,
      add_zero, zero_add]
    rw [← add_assoc, add_self_bits, zero_add]

omit hM hN in
theorem reindex (B : Bits M N) (v : Site M N) :
    ∑ p, B p • label (p - v) = ∑ q, B (q + v) • label q :=
  Fintype.sum_equiv (Equiv.subRight v) _ _ fun p => by simp

/-- Modulo `K`, a set of marks is the sum of the labels of its odd faces. -/
theorem marks_label (B : Bits M N) : (K M N).mkQ B = ∑ q, deg2 B q • label q := by
  have e (p : Site M N) : (fun j => if p = j then (1 : ZMod 2) else 0) = Pi.single p 1 := by
    funext j; simp [Pi.single_apply, eq_comm]
  rw [LinearMap.pi_apply_eq_sum_univ]
  simp only [e, edge_label hM hN, smul_add, sum_add_distrib, deg2, add_smul]
  have r1 := reindex B (1, 0)
  have r2 := reindex B (1, 1)
  have r3 := reindex B (0, 1)
  simp only [Prod.sub_def, Prod.add_def, sub_zero, add_zero] at r1 r2 r3
  rw [r1, r2, r3]

theorem sector_connected (X : Visible M N) (hX : InSector X) : EqvGen Link blankV X := by
  obtain ⟨A, p, d⟩ := X
  obtain ⟨hd, hA⟩ := hX
  simp only at hd hA
  have hf : EvenSite (face p d) := by
    obtain ⟨x, y⟩ := p
    have e1 := even_west hM hN x y
    have e2 := even_north hM hN x y
    have e3 := even_north hM hN (x - 1) y
    cases d <;> simp [face] at hd ⊢ <;> tauto
  obtain ⟨t, ht⟩ := good_even _ hf
  -- The same tour, continued around the face, ends at the pose `(p, d)`.
  have hx : Tour t (p, d) := by
    obtain ⟨x, y⟩ := p
    cases d
    · exact ht
    · simpa [go, right, face] using Tour.scan.mp ht
    · simpa [go, right, face] using Tour.scan.mp (Tour.scan.mp ht)
    · simpa [go, right, face] using Tour.scan.mp (Tour.scan.mp (Tour.scan.mp ht))
  have h0 : label ((0, 0) : Site M N) = 0 := by
    rw [label_eq even_zero (t := 0) (fun B => by rw [add_zero]; exact .refl _), map_zero]
  have key : (K M N).mkQ (toBits A) = (K M N).mkQ t := by
    rw [marks_label hM hN, ← label_eq hf ht]
    have term (q : Site M N) : deg2 (toBits A) q • label q
        = (if q = (0, 0) then label q else 0) + (if q = face p d then label q else 0) := by
      by_cases hq : EvenSite q
      · have := hA q hq
        rw [degree_odd] at this
        have z : deg2 (toBits A) q = 0 ∨ deg2 (toBits A) q = 1 := by
          generalize deg2 (toBits A) q = z; revert z; decide
        by_cases h1 : q = (0, 0) <;> by_cases h2 : q = face p d <;>
          simp only [h1, h2, ite_true, ite_false] at * <;>
          rcases z with z | z <;> simp_all [add_self_bits]
      · simp [label, hq]
    simp only [term, sum_add_distrib, sum_ite_eq', mem_univ, ite_true, h0, zero_add]
  have hk : toBits A - t ∈ K M N := by
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, key, sub_self]
  have u := hk 0
  have v := hx (toBits A - t)
  rw [sub_add_cancel, bits_toBits] at v
  rw [zero_add] at u
  have b : (blankV : Visible M N) = (bits 0, home) := by
    simp only [blankV, home, Prod.mk.injEq, and_true]; funext q; simp [bits]
  rw [b]; exact u.trans _ _ _ v

/-- An equivalence relation that holds along every move of the random chain inside the sector holds
throughout the sector. A scan at a marked site is replaced by a crossing and the reverse of two
moves from the far side. -/
theorem sector_rel (r : Visible M N → Visible M N → Prop) (hr : Equivalence r)
    (hc : ∀ X, InSector X → r X (cross X)) (hs : ∀ X, InSector X → Unmarked X → r X (scan X))
    (X : Visible M N) (hX : InSector X) : r blankV X := by
  have hs' (X : Visible M N) (hX : InSector X) : r X (scan X) := by
    by_cases hu : Unmarked X
    · exact hs X hX hu
    obtain ⟨A, p, d⟩ := X
    have hp : A p = true := by simpa [Unmarked] using hu
    let W : Visible M N := (Function.update A p false, p, right (right d))
    have e1 : scan W = cross (A, p, d) := by
      simp only [W, scan, cross, hp, Bool.not_true]; cases d <;> rfl
    have e2 : cross W = scan (A, p, d) := by
      have : Function.update A p true = A := by rw [← hp]; exact Function.update_eq_self p A
      simp only [W, scan, cross, Function.update_self, Function.update_idem, Bool.not_false, this]
      cases d <;> rfl
    have hW : InSector W := by
      rw [← sector_scan hM hN, e1, sector_cross hM hN]; exact hX
    have a := hs W hW (by simp [W, Unmarked])
    have b := hc W hW
    rw [e1] at a; rw [e2] at b
    exact hr.trans (hc _ hX) (hr.trans (hr.symm a) b)
  have main (X Y : Visible M N) (h : EqvGen Link X Y) :
      (InSector X ↔ InSector Y) ∧ (InSector X → r X Y) := by
    induction h with
    | rel X Y h =>
      rcases h with rfl | rfl
      · exact ⟨(sector_scan hM hN X).symm, hs' X⟩
      · exact ⟨(sector_cross hM hN X).symm, hc X⟩
    | refl X => exact ⟨Iff.rfl, fun _ => hr.refl X⟩
    | symm X Y _ ih => exact ⟨ih.1.symm, fun h => hr.symm (ih.2 (ih.1.mpr h))⟩
    | trans X Y Z _ _ i j =>
      exact ⟨i.1.trans j.1, fun h => hr.trans (i.2 h) (j.2 (i.1.mp h))⟩
  exact (main _ _ (sector_connected hM hN X hX)).2 sector_blank

end Span

end AntIsing.Sampling
