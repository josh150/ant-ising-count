module

public import Connect
public import Chain
@[expose] public section

/-! # When a steady law shows what counting shows -/

set_option autoImplicit false

open Finset

namespace AntIsing.Sampling

open Torus

variable {M N a : ℕ}

/-! ## Counting the hidden phases -/

/-- Phases that look marked, or that look unmarked. -/
def phases (a : ℕ) (b : Bool) : Finset (Fin (a + 2)) := {k | decide (k = Fin.last (a + 1)) = b}

theorem card_phases (a : ℕ) (b : Bool) : #(phases a b) = if b then 1 else a + 1 := by
  cases b
  · have : phases a false = univ.erase (Fin.last (a + 1)) := by ext k; simp [phases]
    rw [this, card_erase_of_mem (mem_univ _)]; simp
  · have : phases a true = {Fin.last (a + 1)} := by ext k; simp [phases]
    rw [this]; simp

variable [NeZero M] [NeZero N]

theorem card_fiber (X : Visible M N) :
    #{s : State M N a | visible s = X} = ∏ p, if X.1 p then 1 else (a + 1) := by
  have e : ({s : State M N a | visible s = X} : Finset _)
      = (Fintype.piFinset fun p => phases a (X.1 p)).image (fun f => (f, X.2)) := by
    ext ⟨f, x⟩
    simp only [mem_filter, mem_univ, true_and, mem_image, Fintype.mem_piFinset]
    constructor
    · rintro rfl; exact ⟨f, fun p => by simp [phases, visible], rfl⟩
    · rintro ⟨g, h, k⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj k
      exact Prod.ext (funext fun p => by simpa [phases, visible] using h p) rfl
  rw [e, card_image_of_injective _ (fun f g h => (Prod.mk.inj h).1), Fintype.card_piFinset]
  exact prod_congr rfl fun p _ => card_phases a _

/-- Exactly one in `a+1` of the hidden states behind an unmarked situation adds a mark. -/
theorem card_adds {X : Visible M N} (hX : Unmarked X) :
    (a + 1) * #{s : State M N a | visible s = X ∧ Adds s} = #{s : State M N a | visible s = X} := by
  let A : Fin (a + 2) := ⟨a, by omega⟩
  let F : Site M N → Finset (Fin (a + 2)) :=
    Function.update (fun p => phases a (X.1 p)) X.2.1 {A}
  have e : ({s : State M N a | visible s = X ∧ Adds s} : Finset _)
      = (Fintype.piFinset F).image (fun f => (f, X.2)) := by
    ext ⟨f, x⟩
    simp only [mem_filter, mem_univ, true_and, mem_image, Fintype.mem_piFinset]
    constructor
    · rintro ⟨rfl, k⟩
      refine ⟨f, fun p => ?_, rfl⟩
      by_cases hp : p = x.1
      · subst hp; simpa [F, visible, A, Fin.ext_iff, Adds] using k
      · simp [F, visible, hp, phases]
    · rintro ⟨g, h, k⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj k
      have h0 : g X.2.1 = A := by simpa [F] using h X.2.1
      refine ⟨Prod.ext (funext fun p => ?_) rfl, by simp [Adds, h0, A]⟩
      by_cases hp : p = X.2.1
      · subst hp
        have : X.1 X.2.1 = false := hX
        simp [visible, h0, this, A, Fin.ext_iff]
      · have := h p
        simpa [F, hp, phases, visible] using this
  rw [card_fiber, e, card_image_of_injective _ (fun f g h => (Prod.mk.inj h).1),
    Fintype.card_piFinset, ← mul_prod_erase univ _ (mem_univ X.2.1),
    ← mul_prod_erase univ (fun p => if X.1 p then 1 else a + 1) (mem_univ X.2.1)]
  have : X.1 X.2.1 = false := hX
  have r : ∏ p ∈ univ.erase X.2.1, #(F p) = ∏ p ∈ univ.erase X.2.1, if X.1 p then 1 else a + 1 :=
    prod_congr rfl fun p hp => by
      simp only [F, Function.update_of_ne (ne_of_mem_erase hp)]; exact card_phases a _
  rw [r]; simp [F, this]

open scoped Classical in
/-- Number of full states in the sector. -/
noncomputable def size (M N a : ℕ) [NeZero M] [NeZero N] : ℕ :=
  #{t : State M N a | InSector (visible t)}

theorem size_pos : 0 < size M N a := by
  classical
  refine card_pos.mpr ⟨((fun _ => 0), (0, 0), .N), ?_⟩
  rw [mem_filter]
  refine ⟨mem_univ _, ?_⟩
  convert (sector_blank : InSector (blankV : Visible M N)) using 1
  simp [visible, blankV, Fin.ext_iff]

theorem uniform_visibleLaw {X : Visible M N} (hX : InSector X) :
    visibleLaw (uniform M N a) X = #{s : State M N a | visible s = X} / size M N a := by
  rw [visibleLaw, sum_congr rfl (g := fun _ => 1 / (size M N a : ℝ)), sum_const, nsmul_eq_mul,
    mul_one_div]
  intro s hs
  rw [uniform, (mem_filter.mp hs).2, ite_eq_left hX]; rfl

theorem uniform_addMass {X : Visible M N} (hX : Unmarked X) :
    addMass (uniform M N a) X = 1 / (a + 1) * visibleLaw (uniform M N a) X := by
  classical
  obtain ⟨u, hu⟩ : ∃ u : ℝ, ∀ s : State M N a, visible s = X → uniform M N a s = u :=
    ⟨_, fun s hs => by rw [uniform, hs]⟩
  have e (S : Finset (State M N a)) (hS : ∀ s ∈ S, visible s = X) :
      ∑ s ∈ S, uniform M N a s = #S * u := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun s hs => hu s (hS s hs)
  rw [addMass, visibleLaw, e _ (by simp +contextual), e _ (by simp), ← card_adds hX]
  push_cast
  field_simp

section Even
variable (hM : 2 ∣ M) (hN : 2 ∣ N)
include hM hN

theorem sector_move (s : State M N a) : InSector (visible (move s)) ↔ InSector (visible s) := by
  by_cases h : (s.1 s.2.1).val < a
  · rw [visible_scan s h, sector_scan hM hN]
  · rw [visible_cross s h, sector_cross hM hN]

/-- Uniform counting on the sector is stationary. -/
theorem uniform_stationary : StationaryLaw (uniform M N a) where
  nonneg s := by unfold uniform; split <;> positivity
  total := by
    classical
    have p : (size M N a : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (size_pos (M := M) (N := N) (a := a)).ne'
    have e (s : State M N a) :
        uniform M N a s = if InSector (visible s) then 1 / (size M N a : ℝ) else 0 := by
      rw [uniform, size]
    rw [sum_congr rfl (fun s _ => e s), ← sum_filter, sum_const, nsmul_eq_mul, ← size]
    exact mul_one_div_cancel p
  sector s h := by by_contra n; exact h (by rw [uniform, ite_eq_right n])
  invariant t := by
    classical
    obtain ⟨s, rfl⟩ := Finite.surjective_of_injective move_injective t
    have : ({r : State M N a | move r = move s} : Finset _) = {s} := by
      ext r; simp [move_injective.eq_iff]
    rw [this, sum_singleton, uniform, uniform]
    simp only [sector_move hM hN]

omit hM hN in
theorem uniform_pos {X : Visible M N} (hX : InSector X) : 0 < visibleLaw (uniform M N a) X := by
  rw [uniform_visibleLaw hX, card_fiber]
  have : 0 < size M N a := size_pos
  have : 0 < ∏ p, if X.1 p then 1 else (a + 1) := prod_pos fun p _ => by split <;> omega
  positivity

open scoped Classical in
/-- The visible law of uniform counting gives each visible state of the sector a weight
`w ^ marks` with `w = 1/(a+1)`, the same for all four corners. -/
theorem uniform_weight {X : Visible M N} (hX : InSector X) :
    visibleLaw (uniform M N a) X = (1 / (a + 1 : ℝ)) ^ marks X /
      ∑ Y : Visible M N with InSector Y, (1 / (a + 1 : ℝ)) ^ marks Y := by
  classical
  let c : ℝ := (a + 1 : ℝ) ^ Fintype.card (Site M N) / size M N a
  have e (Y : Visible M N) (hY : InSector Y) :
      visibleLaw (uniform M N a) Y = c * (1 / (a + 1 : ℝ)) ^ marks Y := by
    have : ((∏ p, if Y.1 p then 1 else (a + 1) : ℕ) : ℝ)
        = (a + 1 : ℝ) ^ Fintype.card (Site M N) * (1 / (a + 1 : ℝ)) ^ marks Y := by
      rw [marks, ← prod_const, prod_filter, ← card_univ (α := Site M N), ← prod_const,
        ← prod_mul_distrib]
      push_cast
      refine prod_congr rfl fun p _ => ?_
      split <;> field_simp
    rw [uniform_visibleLaw hY, card_fiber, this]; ring
  have hU := uniform_stationary (a := a) hM hN
  have t : c * ∑ Y : Visible M N with InSector Y, (1 / (a + 1 : ℝ)) ^ marks Y = 1 := by
    rw [mul_sum, sum_filter]
    refine Eq.trans ?_ (visibleLaw_total hU)
    refine sum_congr rfl fun Y _ => ?_
    by_cases hY : InSector Y
    · rw [ite_eq_left hY, e Y hY]
    · rw [ite_eq_right hY, visibleLaw_sector hU hY]
  rw [e X hX, eq_div_iff (right_ne_zero_of_mul_eq_one t), mul_right_comm, t, one_mul]

/-! ## The random chain -/

theorem uniform_balance (g : Visible M N → ℝ) :
    ∑ X, visibleLaw (uniform M N a) X * expect a g X = ∑ X, visibleLaw (uniform M N a) X * g X :=
  (uniform_stationary hM hN).balance (fun _ => uniform_addMass) g

omit hM hN [NeZero M] [NeZero N] in
theorem weight_bounds (ha : 1 ≤ a) : (0 : ℝ) < 1 / (a + 1) ∧ (0 : ℝ) < 1 - 1 / (a + 1) := by
  have : (1 : ℝ) ≤ a := by exact_mod_cast ha
  refine ⟨by positivity, ?_⟩
  rw [sub_pos, div_lt_one (by positivity)]; linarith

/-- A law balanced for the random chain and supported on the sector is proportional to the uniform
one. The weighted squared changes of the ratio along the chain add up to zero. -/
theorem unique (ha : 1 ≤ a) {ν : State M N a → ℝ} (h : StationaryLaw ν)
    (bal : ∀ g, ∑ X, visibleLaw ν X * expect a g X = ∑ X, visibleLaw ν X * g X) :
    visibleLaw ν = visibleLaw (uniform M N a) := by
  classical
  obtain ⟨w0, w1⟩ := weight_bounds ha
  have hU := uniform_stationary (a := a) hM hN
  set m := visibleLaw (uniform M N a) with hm
  set ρ := visibleLaw ν with hρ
  let f : Visible M N → ℝ := fun X => ρ X / m X
  have mf (X : Visible M N) : ρ X = m X * f X := by
    by_cases hX : InSector X
    · have : m X ≠ 0 := (uniform_pos hX).ne'
      simp only [f]; field_simp
    · rw [hρ, hm, visibleLaw_sector h hX, visibleLaw_sector hU hX, zero_mul]
  let V : Visible M N → ℝ := fun X => expect a (fun Y => (f X - f Y) ^ 2) X
  have V0 (X : Visible M N) : 0 ≤ V X := by
    simp only [V, expect]; split <;> positivity
  have Ve (X : Visible M N) :
      V X = f X ^ 2 + expect a (fun Y => f Y ^ 2) X - 2 * f X * expect a f X := by
    simp only [V, expect]; split <;> ring
  have zero : ∑ X, m X * V X = 0 := by
    have b1 := uniform_balance (a := a) hM hN (fun Y => f Y ^ 2)
    have b2 := bal f
    have : ∑ X, m X * V X = ∑ X, m X * f X ^ 2 + ∑ X, m X * expect a (fun Y => f Y ^ 2) X
        - 2 * ∑ X, ρ X * expect a f X := by
      rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun X _ => by rw [Ve, mf X]; ring
    rw [this, b1, b2, ← hm, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_eq_zero fun X _ => by rw [mf X]; ring
  have each (X : Visible M N) (hX : InSector X) : V X = 0 := by
    have := (sum_eq_zero_iff_of_nonneg
      (fun X _ => mul_nonneg (visibleLaw_nonneg hU X) (V0 X))).mp zero X (mem_univ _)
    exact (mul_eq_zero.mp this).resolve_left (uniform_pos hX).ne'
  have const := sector_rel hM hN (fun X Y => f X = f Y) ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
    (fun X hX => by
      have := each X hX
      simp only [V, expect] at this
      split at this
      · have a1 := mul_nonneg w0.le (sq_nonneg (f X - f (cross X)))
        have a2 := mul_nonneg w1.le (sq_nonneg (f X - f (scan X)))
        have : 1 / (a + 1 : ℝ) * (f X - f (cross X)) ^ 2 = 0 := by linarith
        exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp
          ((mul_eq_zero.mp this).resolve_left w0.ne'))
      · exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this))
    (fun X hX hu => by
      have := each X hX
      simp only [V, expect, hu, ite_true] at this
      have a1 := mul_nonneg w0.le (sq_nonneg (f X - f (cross X)))
      have a2 := mul_nonneg w1.le (sq_nonneg (f X - f (scan X)))
      have : (1 - 1 / (a + 1 : ℝ)) * (f X - f (scan X)) ^ 2 = 0 := by linarith
      exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp
        ((mul_eq_zero.mp this).resolve_left w1.ne')))
  have prop (X : Visible M N) : ρ X = m X * f blankV := by
    by_cases hX : InSector X
    · rw [const X hX]; exact mf X
    · rw [hρ, hm, visibleLaw_sector h hX, visibleLaw_sector hU hX, zero_mul]
  have one : f blankV = 1 := by
    have s := visibleLaw_total h
    rw [← hρ, sum_congr rfl (fun X _ => prop X), ← sum_mul, hm, visibleLaw_total hU, one_mul] at s
    exact s
  funext X; rw [prop X, one, mul_one]

/-- The random chain is irreducible on the sector. -/
theorem irreducible (ha : 1 ≤ a) {X Y : Visible M N} (hX : InSector X) (hY : InSector Y) :
    Relation.ReflTransGen Step X Y := by
  classical
  obtain ⟨w0, w1⟩ := weight_bounds ha
  have hU := uniform_stationary (a := a) hM hN
  -- With a positive stationary law no step can leave a set that is never re-entered.
  have back (Z Z' : Visible M N) (hZ : InSector Z) (hs : Step Z Z') :
      Relation.ReflTransGen Step Z' Z := by
    let g : Visible M N → ℝ := fun T => if Relation.ReflTransGen Step Z' T then 1 else 0
    have g0 (T : Visible M N) : 0 ≤ g T := by simp only [g]; split <;> norm_num
    have closed (T T' : Visible M N) (ht : Step T T') : g T ≤ g T' := by
      by_cases k : Relation.ReflTransGen Step Z' T
      · simp [g, k, k.tail ht]
      · simp only [g, k, ite_false]; exact g0 T'
    have up (T : Visible M N) : g T ≤ expect a g T := by
      have c := closed T _ (.inl rfl)
      unfold expect
      split
      · next hu =>
        have s := closed T _ (.inr ⟨hu, rfl⟩)
        have := mul_le_mul_of_nonneg_left c w0.le
        have := mul_le_mul_of_nonneg_left s w1.le
        linarith
      · exact c
    have bal := uniform_balance (a := a) hM hN g
    have eq := (sum_eq_sum_iff_of_le (fun T _ =>
      mul_le_mul_of_nonneg_left (up T) (visibleLaw_nonneg hU T))).mp bal.symm Z (mem_univ _)
    have eq := mul_left_cancel₀ (uniform_pos hZ).ne' eq
    by_contra n
    have z : g Z = 0 := by simp [g, n]
    have one : g Z' = 1 := by simp [g, Relation.ReflTransGen.refl]
    rw [z] at eq
    unfold expect at eq
    split at eq
    · have a1 := mul_nonneg w0.le (g0 (cross Z))
      have a2 := mul_nonneg w1.le (g0 (scan Z))
      rcases hs with rfl | ⟨_, rfl⟩
      · rw [one] at eq; linarith
      · rw [one] at eq; linarith
    · next hu =>
      rcases hs with rfl | ⟨hu', _⟩
      · rw [one] at eq; exact zero_ne_one eq
      · exact hu hu'
  have both := sector_rel hM hN
    (fun S T => Relation.ReflTransGen Step S T ∧ Relation.ReflTransGen Step T S)
    ⟨fun _ => ⟨.refl, .refl⟩, fun h => ⟨h.2, h.1⟩, fun h k => ⟨h.1.trans k.1, k.2.trans h.2⟩⟩
    (fun T hT => ⟨.single (.inl rfl), back T _ hT (.inl rfl)⟩)
    (fun T hT hu => ⟨.single (.inr ⟨hu, rfl⟩), back T _ hT (.inr ⟨hu, rfl⟩)⟩)
  exact (both X hX).2.trans (both Y hY).1

/-! ## The criterion -/

/-- **The criterion.** Let `a ≥ 1` and let both sides of the torus be even. A stationary law of the `RᵃLL` ant
in the sector has the visible law of uniform counting if and only if, at every visible state of
positive probability whose current site is unmarked, the conditional probability that the coming move
adds a mark is `1/(a+1)`. -/
theorem criterion (ha : 1 ≤ a) {ν : State M N a → ℝ} (h : StationaryLaw ν) :
    visibleLaw ν = visibleLaw (uniform M N a) ↔
      ∀ X, 0 < visibleLaw ν X → Unmarked X → addChance ν X = 1 / (a + 1) := by
  constructor
  · intro e X pos hX
    have k : addMass ν X = 1 / (a + 1) * visibleLaw ν X := by
      rw [h.addMass_eq hX, e, ← (uniform_stationary hM hN).addMass_eq hX, uniform_addMass hX]
    exact (div_eq_iff pos.ne').mpr k
  · intro rate
    refine unique hM hN ha h (h.balance fun X hX => ?_)
    rcases (visibleLaw_nonneg h X).eq_or_lt with z | pos
    · refine le_antisymm ?_ ?_
      · rw [← z, mul_zero]
        refine (sum_le_sum_of_subset_of_nonneg ?_ fun s _ _ => h.nonneg s).trans z.symm.le
        exact fun s hs => by simp only [mem_filter] at hs ⊢; exact ⟨hs.1, hs.2.1⟩
      · rw [← z, mul_zero]; exact sum_nonneg fun s _ => h.nonneg s
    · exact (div_eq_iff pos.ne').mp (rate X pos hX)

/-- Uniform time on the cycle through any state of the sector is a stationary law. -/
theorem cycle_stationary (s₀ : State M N a) (h₀ : InSector (visible s₀)) :
    StationaryLaw (cycleLaw s₀) := by
  classical
  set n := Function.minimalPeriod move s₀ with hn
  have pos : 0 < n :=
    Function.minimalPeriod_pos_of_mem_periodicPts (move_injective.mem_periodicPts s₀)
  have pos' : (n : ℝ) ≠ 0 := by exact_mod_cast pos.ne'
  have form (t : State M N a) :
      cycleLaw s₀ t = (∑ i ∈ range n, if move^[i] s₀ = t then (1 : ℝ) else 0) / n := by
    rw [cycleLaw, ← hn, sum_boole]
  refine ⟨fun t => by rw [form]; positivity, ?_, ?_, ?_⟩
  · simp only [form]
    rw [← sum_div, sum_comm]
    simp [pos']
  · intro t ht
    rw [form] at ht
    obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero (left_ne_zero_of_mul ht)
    have e : move^[i] s₀ = t := by by_contra n; simp [n] at hi
    rw [← e]
    clear hi e ht
    induction i with
    | zero => exact h₀
    | succ i ih => rw [Function.iterate_succ_apply', sector_move hM hN]; exact ih
  · intro t
    simp only [form]
    rw [← sum_div, sum_comm]
    congr 1
    have e (i : ℕ) : (∑ s with move s = t, if move^[i] s₀ = s then (1 : ℝ) else 0)
        = if move^[i + 1] s₀ = t then 1 else 0 := by
      rw [sum_ite_eq, Function.iterate_succ_apply']; simp
    simp only [e]
    have s1 := sum_range_succ (fun i => if move^[i] s₀ = t then (1 : ℝ) else 0) n
    have s2 := sum_range_succ' (fun i => if move^[i] s₀ = t then (1 : ℝ) else 0) n
    have per : move^[n] s₀ = s₀ := Function.iterate_minimalPeriod
    rw [per] at s1
    simp only [Function.iterate_zero, id] at s2
    exact (add_right_cancel (s1.symm.trans s2)).symm

/-- The criterion for the time averages of a single cycle. -/
theorem cycle_criterion (ha : 1 ≤ a) (s₀ : State M N a) (h₀ : InSector (visible s₀)) :
    visibleLaw (cycleLaw s₀) = visibleLaw (uniform M N a) ↔
      ∀ X, 0 < visibleLaw (cycleLaw s₀) X → Unmarked X →
        addChance (cycleLaw s₀) X = 1 / (a + 1) :=
  criterion hM hN ha (cycle_stationary hM hN s₀ h₀)

end Even

end AntIsing.Sampling
