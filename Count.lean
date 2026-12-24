module

public import Model
@[expose] public section

/-! # The count on any finite board -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Finset

namespace AntIsing

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {n : ℕ}

/-! ## The move keeps the charge and permutes the states -/

section Move
variable [NeZero n] (B : Board V E) (left : Fin n → Bool)

theorem flip_flip (d : E × Bool) : flip (flip d) = d := by simp [flip]

theorem move_injective : Function.Injective (B.move left) := by
  rintro ⟨f, d⟩ ⟨f', d'⟩ h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  have h2 := B.next.injective h2
  simp only at h1 h2
  have e : d.1 = d'.1 := by
    have := congrArg Prod.fst h2
    split at this <;> split at this <;> simpa [flip] using this
  have hf : f = f' := by
    funext x
    have := congrFun h1 x
    by_cases hx : x = d.1
    · subst hx
      rw [Function.update_self, e, Function.update_self] at this
      rw [e]; exact add_right_cancel this
    · rwa [Function.update_of_ne hx, Function.update_of_ne (e ▸ hx)] at this
  subst hf
  rw [e] at h2
  split at h2
  · exact congrArg (Prod.mk f) (by rw [← flip_flip d, h2, flip_flip])
  · exact congrArg (Prod.mk f) h2

/-- The move is a permutation of all states. -/
theorem move_bijective : Function.Bijective (B.move left) :=
  Finite.injective_iff_bijective.mp (move_injective B left)

/-- `markedDeg` as a sum over doors. -/
theorem markedDeg_eq (A : Finset E) (v : V) :
    B.markedDeg A v = ∑ e ∈ A, ((if B.room (e, true) = v then 1 else 0)
      + if B.room (e, false) = v then 1 else 0) := by
  rw [Board.markedDeg, card_filter, Fintype.sum_prod_type, ← sum_subset (subset_univ A)]
  · refine sum_congr rfl fun e he => ?_
    simp only [he, true_and]
    exact Fintype.sum_bool _
  · intro e _ he
    simp [he]

/-- **The charge is conserved**, whatever its value, when the marks fit the word. -/
theorem charge_move {mark : Fin n → Bool} (h : Fits mark left) (s : State E n) :
    B.charge mark (B.move left s) = B.charge mark s := by
  obtain ⟨f, ⟨e, b⟩⟩ := s
  ext v
  simp only [Board.charge, mem_filter, mem_univ, true_and, Board.move, B.room_next]
  have key := h (f e)
  set A := marked mark ((f, (e, b)) : State E n) with hA
  have hmem : e ∈ A ↔ mark (f e) = true := by simp [hA, marked]
  cases hl : left (f e)
  · -- `R`: nothing changes
    have : marked mark ((Function.update f e (f e + 1), B.next (e, b)) : State E n) = A := by
      ext x
      by_cases hx : x = e
      · subst hx; simp [hA, marked, key, hl]
      · simp [hA, marked, hx]
    simp only [Bool.false_eq_true, ite_false]
    rw [show marked mark _ = A from this]
  · -- `L`: door `e` is toggled and the ant changes sides
    simp only [ite_true]
    have hB : ∀ x, x ∈ marked mark
        ((Function.update f e (f e + 1), B.next (flip (e, b))) : State E n) ↔
          (if x = e then e ∉ A else x ∈ A) := by
      intro x
      by_cases hx : x = e
      · subst hx; simp [hmem, marked, key, hl]
      · simp [hA, marked, hx]
    set A' := marked mark ((Function.update f e (f e + 1), B.next (flip (e, b))) : State E n)
    have hE : A'.erase e = A.erase e := by
      ext x; by_cases hx : x = e <;> simp [hx, hB]
    let c := (if B.room (e, true) = v then 1 else 0) + if B.room (e, false) = v then 1 else 0
    have hsum : B.markedDeg A' v + B.markedDeg A v
        = 2 * B.markedDeg (A.erase e) v + c := by
      by_cases he : e ∈ A
      · have h' : A' = A.erase e := by rw [← hE, erase_eq_of_notMem]; simp [hB, he]
        rw [h', markedDeg_eq, markedDeg_eq, ← add_sum_erase A _ he]; ring
      · have h' : e ∈ A' := by simp [hB, he]
        have h'' : A.erase e = A := erase_eq_of_notMem he
        rw [markedDeg_eq B A', ← add_sum_erase A' _ h', hE, h'', markedDeg_eq]; ring
    have hc : c = (if v = B.room (flip (e, b)) then 1 else 0)
        + if v = B.room (e, b) then 1 else 0 := by
      cases b <;> simp only [c, flip, eq_comm, Bool.not_true, Bool.not_false]
      exact add_comm _ _
    change Odd (B.markedDeg A' v + _) ↔ Odd (B.markedDeg A v + _)
    rw [Nat.odd_iff, Nat.odd_iff]
    omega

end Move

/-! ## Marks that fit a word -/

section Marks
variable [NeZero n]

/-- With an even number of `L` the parity marks fit the word, also across the wrap. -/
theorem parityMark_fits (left : Fin n → Bool) (h : Even #{j : Fin n | left j = true}) :
    Fits (parityMark left) left := by
  intro k
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have step : #{j : Fin n | j ≤ k ∧ left j = true}
      = #{j : Fin n | j < k ∧ left j = true} + if left k then 1 else 0 := by
    have one : (if left k = true then 1 else 0)
        = ∑ j, if j = k then (if left j = true then 1 else 0) else 0 := by simp
    rw [card_filter, card_filter, one, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy j k with hj | hj | hj
    · simp [hj, hj.le, show j ≠ k from hj.ne]
    · simp [hj]
    · simp [hj.not_ge, hj.not_gt, show j ≠ k from hj.ne']
  have wrap : (Odd #{j : Fin n | j < k + 1 ∧ left j = true})
      ↔ Odd #{j : Fin n | j ≤ k ∧ left j = true} := by
    by_cases hk : k.val + 1 < n
    · have hv : (k + 1).val = k.val + 1 := by
        rw [Fin.val_add, Fin.val_one']
        rw [Nat.add_mod_mod, Nat.mod_eq_of_lt hk]
      have : ∀ j : Fin n, j < k + 1 ↔ j ≤ k := fun j => by
        rw [Fin.lt_def, hv, Fin.le_def]; omega
      simp only [this]
    · have hv : (k + 1).val = 0 := by
        rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod,
          show k.val + 1 = n by omega, Nat.mod_self]
      have a : ∀ j : Fin n, ¬ j < k + 1 := fun j => by rw [Fin.lt_def, hv]; omega
      have b : ∀ j : Fin n, j ≤ k := fun j => by rw [Fin.le_def]; omega
      simp only [a, b, false_and, true_and, filter_false, card_empty]
      simpa using h
  unfold parityMark
  rw [Bool.eq_iff_iff, decide_eq_true_iff, wrap, step]
  cases left k <;> simp [Nat.odd_add_one, -Nat.not_odd_iff_even]

/-- Complementing the marks keeps the fit. -/
theorem Fits.compl {mark left : Fin n → Bool} (h : Fits mark left) :
    Fits (fun k => !mark k) left := fun k => by simp [h k]

omit [NeZero n] in
theorem markCount_compl (mark : Fin n → Bool) :
    markCount (fun k => !mark k) + markCount mark = n := by
  have := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun k => mark k = true)
  simp only [markCount, Bool.not_eq_true', card_univ, Fintype.card_fin] at *
  simp only [Bool.not_eq_true] at this
  omega

/-- A word with an even number of `L` has marks that fit it with fewer than half of the phases
marked, unless its parity marks are exactly half of the phases. -/
theorem exists_marks (left : Fin n → Bool) (h : Even #{j : Fin n | left j = true})
    (hh : 2 * markCount (parityMark left) ≠ n) :
    ∃ mark, Fits mark left ∧ 2 * markCount mark < n := by
  rcases lt_or_gt_of_ne hh with h' | h'
  · exact ⟨_, parityMark_fits left h, h'⟩
  · refine ⟨_, (parityMark_fits left h).compl, ?_⟩
    have := markCount_compl (parityMark left)
    omega

end Marks

/-! ## Weighted edge sets and spin sums -/

section Ising
variable (B : Board V E)

/-- The value of a spin. -/
def sgn (x : ℤˣ) : ℝ := ((x : ℤ) : ℝ)

theorem sgn_sum (k : ℕ) : ∑ x : ℤˣ, sgn x ^ k = if Even k then 2 else 0 := by
  have : (univ : Finset ℤˣ) = {1, -1} := by decide
  rw [this, sum_pair (by decide)]
  by_cases h : Even k
  · simp [sgn, h, h.neg_one_pow]; norm_num
  · simp [sgn, h, (Nat.not_even_iff_odd.mp h).neg_one_pow]

/-- Edge sets whose odd vertices are `O` and `v`, or none when `v = O`. -/
def Board.Joins (O v : V) (A : Finset E) : Prop :=
  ∀ u, Odd (B.markedDeg A u + if u = v then 1 else 0) ↔ u = O

instance (O v : V) (A : Finset E) : Decidable (B.Joins O v A) := by
  unfold Board.Joins; infer_instance

/-- Sum of `w ^ |A|` over the edge sets that join `O` to `v`. -/
def Board.Z (w : ℝ) (O v : V) : ℝ := ∑ A : Finset E with B.Joins O v A, w ^ #A

theorem prod_doors (A : Finset E) (σ : V → ℤˣ) :
    ∏ e ∈ A, sgn (σ (B.room (e, true))) * sgn (σ (B.room (e, false)))
      = ∏ u, sgn (σ u) ^ B.markedDeg A u := by
  simp only [markedDeg_eq, ← prod_pow_eq_pow_sum]
  rw [prod_comm]
  refine prod_congr rfl fun e _ => ?_
  simp only [pow_add, prod_mul_distrib, pow_ite, pow_one, pow_zero]
  simp

/-- **The high-temperature expansion.** The reusable identity between spin sums and edge sets. -/
theorem spin_sum (w : ℝ) (O v : V) :
    ∑ σ : V → ℤˣ, sgn (σ O) * sgn (σ v) *
        ∏ e, (1 + w * (sgn (σ (B.room (e, true))) * sgn (σ (B.room (e, false)))))
      = 2 ^ Fintype.card V * B.Z w O v := by
  have expand (σ : V → ℤˣ) : sgn (σ O) * sgn (σ v) *
        ∏ e, (1 + w * (sgn (σ (B.room (e, true))) * sgn (σ (B.room (e, false)))))
      = ∑ A : Finset E, w ^ #A * ∏ u, sgn (σ u) ^
          (B.markedDeg A u + (if u = v then 1 else 0) + if u = O then 1 else 0) := by
    rw [prod_one_add, powerset_univ, mul_sum]
    refine sum_congr rfl fun A _ => ?_
    rw [prod_mul_distrib, prod_const, prod_doors]
    simp only [pow_add, prod_mul_distrib, pow_ite, pow_one, pow_zero, prod_ite_eq', mem_univ,
      ite_true]
    ring
  rw [sum_congr rfl fun σ _ => expand σ, sum_comm, Board.Z, mul_sum, sum_filter]
  refine sum_congr rfl fun A _ => ?_
  rw [← mul_sum, ← Fintype.piFinset_univ, ← prod_univ_sum (fun _ => (univ : Finset ℤˣ))
    (fun u x => sgn x ^ (B.markedDeg A u + (if u = v then 1 else 0) + if u = O then 1 else 0))]
  simp only [sgn_sum]
  have par (u : V) : Even (B.markedDeg A u + (if u = v then 1 else 0) + if u = O then 1 else 0)
      ↔ (Odd (B.markedDeg A u + if u = v then 1 else 0) ↔ u = O) := by
    by_cases h : u = O
    · simp [h, Nat.even_add_one]
    · simp [h]
  by_cases h : B.Joins O v A
  · rw [ite_eq_left h, prod_congr rfl fun u _ => ite_eq_left ((par u).mpr (h u)), prod_const, card_univ]
    ring
  · rw [ite_eq_right h]
    obtain ⟨u, hu⟩ := not_forall.mp h
    rw [prod_eq_zero (mem_univ u) (ite_eq_right (mt (par u).mp hu)), mul_zero]

theorem exp_door {K w : ℝ} (hK : Real.tanh K = w) (x y : ℤˣ) :
    Real.exp (K * (sgn x * sgn y)) = Real.cosh K * (1 + w * (sgn x * sgn y)) := by
  have hc := (Real.cosh_pos K).ne'
  have hs : Real.cosh K * w = Real.sinh K := by
    rw [← hK, Real.tanh_eq_sinh_div_cosh]; field_simp
  have : sgn x * sgn y = 1 ∨ sgn x * sgn y = -1 := by
    rcases Int.units_eq_one_or x with rfl | rfl <;> rcases Int.units_eq_one_or y with rfl | rfl <;>
      simp [sgn]
  rcases this with h | h <;> rw [h]
  · rw [mul_one, mul_one, mul_add, hs, mul_one, Real.cosh_add_sinh]
  · rw [show K * -1 = -K by ring, show 1 + w * -1 = 1 - w by ring, mul_sub, hs, mul_one,
      Real.cosh_sub_sinh]

theorem exp_agree {K w : ℝ} (hK : Real.tanh K = w) (σ : V → ℤˣ) :
    Real.exp (K * B.agree σ) = Real.cosh K ^ Fintype.card E *
      ∏ e, (1 + w * (sgn (σ (B.room (e, true))) * sgn (σ (B.room (e, false))))) := by
  rw [Board.agree, mul_sum, Real.exp_sum, ← card_univ, ← prod_const, ← prod_mul_distrib]
  exact prod_congr rfl fun e _ => exp_door hK _ _

/-- The numerator and the denominator of the correlation, as sums over edge sets. -/
theorem corr_num {K w : ℝ} (hK : Real.tanh K = w) (O v : V) :
    ∑ σ : V → ℤˣ, ((σ O : ℤ) : ℝ) * ((σ v : ℤ) : ℝ) * Real.exp (K * B.agree σ)
      = Real.cosh K ^ Fintype.card E * 2 ^ Fintype.card V * B.Z w O v := by
  rw [mul_assoc, ← spin_sum, mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [exp_agree B hK]; simp only [sgn]; ring

theorem Z_self_pos {K w : ℝ} (hK : Real.tanh K = w) (O : V) :
    Real.cosh K ^ Fintype.card E * 2 ^ Fintype.card V * B.Z w O O
      = ∑ σ : V → ℤˣ, Real.exp (K * B.agree σ) ∧ 0 < B.Z w O O := by
  have h : Real.cosh K ^ Fintype.card E * 2 ^ Fintype.card V * B.Z w O O
      = ∑ σ : V → ℤˣ, Real.exp (K * B.agree σ) := by
    rw [← corr_num B hK]
    refine sum_congr rfl fun σ _ => ?_
    rcases Int.units_eq_one_or (σ O) with h | h <;> simp [h]
  refine ⟨h, ?_⟩
  have p : 0 < ∑ σ : V → ℤˣ, Real.exp (K * B.agree σ) :=
    sum_pos (fun σ _ => Real.exp_pos _) univ_nonempty
  rw [← h] at p
  have c : 0 < Real.cosh K ^ Fintype.card E * 2 ^ Fintype.card V :=
    mul_pos (pow_pos (Real.cosh_pos K) _) (by positivity)
  exact pos_of_mul_pos_right p c.le

/-- The correlation is a ratio of weighted counts of edge sets. -/
theorem corr_eq {K w : ℝ} (hK : Real.tanh K = w) (O v : V) :
    B.corr K O v = B.Z w O v / B.Z w O O := by
  have c : Real.cosh K ^ Fintype.card E * 2 ^ Fintype.card V ≠ 0 :=
    (mul_pos (pow_pos (Real.cosh_pos K) _) (by positivity)).ne'
  rw [Board.corr, corr_num B hK, ← (Z_self_pos B hK O).1, mul_div_mul_left _ _ c]

end Ising

/-! ## Counting states -/

section Count
variable (B : Board V E) (mark : Fin n → Bool)

theorem markCount_le : markCount mark ≤ n := (card_le_univ _).trans_eq (Fintype.card_fin n)

/-- Which doors are marked fixes the class of each phase and nothing else: the phases can be chosen
freely and separately within their classes. Here `g e` is any set of phases asked for at door `e`. -/
theorem card_phases (A : Finset E) (g : E → Finset (Fin n)) :
    #{f : E → Fin n | (∀ e, mark (f e) = true ↔ e ∈ A) ∧ ∀ e, f e ∈ g e}
      = ∏ e, #{k ∈ g e | mark k = decide (e ∈ A)} := by
  rw [← Fintype.card_piFinset]
  congr 1
  ext f
  simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, ← forall_and]
  refine forall_congr' fun e => ?_
  cases h : mark (f e) <;> by_cases k : e ∈ A <;> simp [k]

/-- Behind each set `A` of marked doors, with the ant at a given side, there are
`m ^ |A| * (n - m) ^ (|E| - |A|)` states. -/
theorem card_visible (A : Finset E) (d : E × Bool) :
    #{s : State E n | marked mark s = A ∧ s.2 = d}
      = markCount mark ^ #A * (n - markCount mark) ^ (Fintype.card E - #A) := by
  have hF : ∀ b, #{k : Fin n | mark k = b} = if b then markCount mark else n - markCount mark := by
    have := markCount_compl mark
    intro b; cases b
    · simp only [markCount, Bool.not_eq_true'] at this ⊢; simp; omega
    · simp [markCount]
  have e : ({s : State E n | marked mark s = A ∧ s.2 = d} : Finset _)
      = ({f : E → Fin n | (∀ e, mark (f e) = true ↔ e ∈ A) ∧ ∀ e, f e ∈ (univ : Finset (Fin n))}
          : Finset _).image (fun f => (f, d)) := by
    ext ⟨f, x⟩
    simp only [mem_filter, mem_univ, true_and, mem_image, Prod.mk.injEq, marked, Finset.ext_iff,
      implies_true, and_true]
    exact ⟨fun ⟨h, k⟩ => ⟨f, h, rfl, k.symm⟩, fun ⟨g, h, k, l⟩ => ⟨k ▸ h, l.symm⟩⟩
  rw [e, card_image_of_injective _ (fun f g h => (Prod.mk.inj h).1), card_phases]
  simp only [hF, decide_eq_true_eq]
  rw [prod_ite, prod_const, prod_const, filter_mem_eq_inter, univ_inter, ← card_compl]
  congr 2
  congr 1
  ext; simp

theorem charge_iff (O : V) (s : State E n) :
    B.charge mark s = {O} ↔ B.Joins O (B.room s.2) (marked mark s) := by
  simp [Board.charge, Board.Joins, Finset.ext_iff]

/-- The number of states of charge `{O}` with the ant at a given side. -/
theorem card_side (hm : 2 * markCount mark < n) (O : V) (d : E × Bool) :
    (#{s : State E n | B.charge mark s = {O} ∧ s.2 = d} : ℝ)
      = ((n : ℝ) - markCount mark) ^ Fintype.card E *
        B.Z (markCount mark / (n - markCount mark)) O (B.room d) := by
  have hle := markCount_le mark
  have hne : (n : ℝ) - markCount mark ≠ 0 := by
    have : (2 * markCount mark : ℝ) < n := by exact_mod_cast hm
    have : (0 : ℝ) ≤ markCount mark := by positivity
    intro h; linarith
  rw [card_eq_sum_card_fiberwise (f := marked mark) (t := (univ : Finset (Finset E)))
    (fun _ _ => mem_coe.mpr (mem_univ _)), Board.Z, mul_sum, sum_filter]
  push_cast
  refine sum_congr rfl fun A _ => ?_
  by_cases h : B.Joins O (B.room d) A
  · have : ({s ∈ ({s : State E n | B.charge mark s = {O} ∧ s.2 = d} : Finset _) |
        marked mark s = A}) = ({s : State E n | marked mark s = A ∧ s.2 = d} : Finset _) := by
      ext s
      simp only [mem_filter, mem_univ, true_and, charge_iff]
      constructor
      · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h3, h2⟩
      · rintro ⟨rfl, rfl⟩; exact ⟨⟨h, rfl⟩, rfl⟩
    rw [ite_eq_left h, this, card_visible]
    push_cast [Nat.cast_sub hle]
    have hA : #A ≤ Fintype.card E := card_le_univ A
    rw [div_pow, ← Nat.add_sub_of_le hA, Nat.add_sub_cancel_left, pow_add]
    field_simp
  · rw [ite_eq_right h, Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff]
    rintro s hs rfl
    simp only [mem_filter, mem_univ, true_and, charge_iff] at hs
    obtain ⟨h1, rfl⟩ := hs
    exact h h1

theorem card_split (O : V) (P : State E n → Prop) [DecidablePred P] (S : Finset (E × Bool))
    (hP : ∀ s, P s ↔ s.2 ∈ S) :
    #{s : State E n | B.charge mark s = {O} ∧ P s}
      = ∑ d ∈ S, #{s : State E n | B.charge mark s = {O} ∧ s.2 = d} := by
  rw [card_eq_sum_card_fiberwise (f := Prod.snd) (t := S)
    (fun s hs => by simpa [hP] using (mem_filter.mp hs).2.2)]
  refine sum_congr rfl fun d hd => congrArg card ?_
  ext s
  simp only [mem_filter, mem_univ, true_and, hP]
  constructor
  · rintro ⟨⟨a, _⟩, c⟩; exact ⟨a, c⟩
  · rintro ⟨a, rfl⟩; exact ⟨⟨a, hd⟩, rfl⟩

theorem sum_sides (g : V → ℝ) : ∑ d, g (B.room d) = ∑ u, (B.deg u : ℝ) * g u := by
  rw [← sum_fiberwise univ B.room]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_congr rfl (g := fun _ => g u) (fun d hd => by rw [(mem_filter.mp hd).2]), sum_const,
    nsmul_eq_mul, Board.deg]

theorem prob_of_sides (hm : 2 * markCount mark < n) {K : ℝ}
    (hK : Real.tanh K = markCount mark / (n - markCount mark)) (O : V)
    (P : State E n → Prop) [DecidablePred P] (S : Finset (E × Bool)) (hP : ∀ s, P s ↔ s.2 ∈ S) :
    B.prob mark O P = (∑ d ∈ S, B.corr K O (B.room d)) / ∑ u, B.deg u * B.corr K O u := by
  have hz := (Z_self_pos B hK O).2.ne'
  have hc : ((n : ℝ) - markCount mark) ^ Fintype.card E ≠ 0 := by
    refine pow_ne_zero _ ?_
    have : (2 * markCount mark : ℝ) < n := by exact_mod_cast hm
    have : (0 : ℝ) ≤ markCount mark := by positivity
    intro h; linarith
  have tot : #{s : State E n | B.charge mark s = {O}}
      = ∑ d, #{s : State E n | B.charge mark s = {O} ∧ s.2 = d} := by
    rw [← card_split B mark O (fun _ => True) univ (by simp)]; simp
  rw [Board.prob, card_split B mark O P S hP, tot, ← sum_sides B (B.corr K O)]
  push_cast
  simp only [card_side B mark hm, corr_eq B hK, ← mul_sum, ← sum_div]
  rw [mul_div_mul_left _ _ hc, div_div_div_cancel_right₀ hz]

end Count

/-! ## The theorems -/

section Main
variable (B : Board V E) {mark : Fin n → Bool} {K : ℝ}

/-- **The ant's side.** Under equal counting of all states of charge `{O}`, each side has
probability proportional to the Ising correlation of its room with `O`. -/
theorem side_law (hm : 2 * markCount mark < n)
    (hK : Real.tanh K = markCount mark / (n - markCount mark)) (O : V) (d : E × Bool) :
    B.prob mark O (fun s => s.2 = d) = B.corr K O (B.room d) / ∑ u, B.deg u * B.corr K O u := by
  rw [prob_of_sides B mark hm hK O _ {d} (by simp), sum_singleton]

/-- **The ant's room.** Under equal counting of all states of charge `{O}`, the ant is in room `v`
with probability `deg(v) ⟨σ_O σ_v⟩ / Σ_u deg(u) ⟨σ_O σ_u⟩`, where `tanh K = m / (n - m)`. -/
theorem room_law (hm : 2 * markCount mark < n)
    (hK : Real.tanh K = markCount mark / (n - markCount mark)) (O v : V) :
    B.prob mark O (fun s => B.room s.2 = v)
      = B.deg v * B.corr K O v / ∑ u, B.deg u * B.corr K O u := by
  rw [prob_of_sides B mark hm hK O _ {d | B.room d = v} (by simp),
    sum_congr rfl (g := fun _ => B.corr K O v) (fun d hd => by rw [(mem_filter.mp hd).2]),
    sum_const, nsmul_eq_mul, Board.deg]

/-- **The ant's door**, from the rooms on its two sides. -/
theorem door_law (hm : 2 * markCount mark < n)
    (hK : Real.tanh K = markCount mark / (n - markCount mark)) (O : V) (e : E) :
    B.prob mark O (fun s => s.2.1 = e)
      = (B.corr K O (B.room (e, true)) + B.corr K O (B.room (e, false)))
        / ∑ u, B.deg u * B.corr K O u := by
  rw [prob_of_sides B mark hm hK O _ {(e, true), (e, false)}
    (by rintro ⟨f, ⟨x, b⟩⟩; cases b <;> simp), sum_pair (by simp)]

/-- **The marks.** Given compatible marks `A` and side `d`, their joint probability is
`w ^ |A| / Σ_c Z(O, room c)` with `w = m / (n - m)`: one factor `w` for each marked door, and nothing
else about the side. -/
theorem marks_law (hm : 2 * markCount mark < n) (O : V) {A : Finset E} {d : E × Bool}
    (h : B.Joins O (B.room d) A) :
    B.prob mark O (fun s => marked mark s = A ∧ s.2 = d)
      = (markCount mark / (n - markCount mark) : ℝ) ^ #A
        / ∑ c, B.Z (markCount mark / (n - markCount mark)) O (B.room c) := by
  have hle := markCount_le mark
  have hne : (n : ℝ) - markCount mark ≠ 0 := by
    have : (2 * markCount mark : ℝ) < n := by exact_mod_cast hm
    have : (0 : ℝ) ≤ markCount mark := by positivity
    intro h; linarith
  have tot : #{s : State E n | B.charge mark s = {O}}
      = ∑ d, #{s : State E n | B.charge mark s = {O} ∧ s.2 = d} := by
    rw [← card_split B mark O (fun _ => True) univ (by simp)]; simp
  have num : ({s : State E n | B.charge mark s = {O} ∧ marked mark s = A ∧ s.2 = d} : Finset _)
      = ({s : State E n | marked mark s = A ∧ s.2 = d} : Finset _) := by
    ext s
    simp only [mem_filter, mem_univ, true_and, charge_iff, and_iff_right_iff_imp]
    rintro ⟨rfl, rfl⟩; exact h
  rw [Board.prob, num, tot, card_visible]
  push_cast [Nat.cast_sub hle]
  simp only [card_side B mark hm, ← mul_sum]
  have hA : #A ≤ Fintype.card E := card_le_univ A
  have e : (markCount mark : ℝ) ^ #A * ((n : ℝ) - markCount mark) ^ (Fintype.card E - #A)
      = ((n : ℝ) - markCount mark) ^ Fintype.card E
        * (markCount mark / (n - markCount mark) : ℝ) ^ #A := by
    rw [div_pow, ← Nat.add_sub_of_le hA, Nat.add_sub_cancel_left, pow_add]
    field_simp
  rw [e, mul_div_mul_left _ _ (pow_ne_zero _ hne)]

/-- **Equal counting is a steady law.** One move permutes the states of charge `{O}`. -/
theorem steady [NeZero n] {left : Fin n → Bool} (h : Fits mark left) (O : V) :
    Set.BijOn (B.move left) {s | B.charge mark s = {O}} {s | B.charge mark s = {O}} := by
  refine ⟨fun s hs => ?_, (move_injective B left).injOn, fun t ht => ?_⟩
  · simpa [charge_move B left h] using hs
  · obtain ⟨s, rfl⟩ := (move_bijective B left).2 t
    exact ⟨s, by simpa [charge_move B left h] using ht, rfl⟩

/-- So the chance of any event is the same before and after a move. -/
theorem prob_move [NeZero n] {left : Fin n → Bool} (h : Fits mark left) (O : V)
    (P : State E n → Prop) [DecidablePred P] :
    B.prob mark O (fun s => P (B.move left s)) = B.prob mark O P := by
  unfold Board.prob
  congr 2
  refine card_bij (fun s _ => B.move left s) (fun s hs => ?_)
    (fun _ _ _ _ e => move_injective B left e) (fun t ht => ?_)
  · simpa [charge_move B left h] using hs
  · obtain ⟨s, rfl⟩ := (move_bijective B left).2 t
    exact ⟨s, by simpa [charge_move B left h] using ht, rfl⟩

/-- With every phase equal and unmarked, the charge is the ant's own room. -/
theorem charge_flat {k : Fin n} (hk : mark k = false) (d : E × Bool) :
    B.charge mark (flat k d) = {B.room d} := by
  ext v
  by_cases h : v = B.room d <;> simp [Board.charge, flat, marked, hk, Board.markedDeg, h]

/-- The laws are about something: if `O` has a door, some state has charge `{O}`. -/
theorem exists_state (hm : 2 * markCount mark < n) {O : V} (hO : 0 < B.deg O) :
    ∃ s : State E n, B.charge mark s = {O} := by
  obtain ⟨d, hd⟩ := card_pos.mp hO
  have : ∃ k, mark k = false := by
    by_contra c
    push Not at c
    have : markCount mark = n := by simp [markCount, c]
    omega
  obtain ⟨k, hk⟩ := this
  exact ⟨flat k d, by rw [charge_flat B hk, (mem_filter.mp hd).2]⟩

/-- The coupling exists, and here it is. For `RRRLL` it is `log (5/3) / 2`. -/
theorem coupling {m n : ℕ} (h : 2 * m < n) :
    Real.tanh (Real.log (n / (n - 2 * m)) / 2) = m / (n - m) := by
  have h' : (2 * m : ℝ) < n := by exact_mod_cast h
  have m0 : (0 : ℝ) ≤ m := by positivity
  have h1 : (0 : ℝ) < n - 2 * m := by linarith
  have h2 : (0 : ℝ) < n - m := by linarith
  have h3 : (0 : ℝ) < n := by linarith
  set x := Real.log (n / (n - 2 * m)) / 2
  have hx : Real.exp x * Real.exp x = n / (n - 2 * m) := by
    rw [← Real.exp_add, add_halves, Real.exp_log (by positivity)]
  have p := Real.exp_pos x
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
  have : (Real.exp x - (Real.exp x)⁻¹) / 2 / ((Real.exp x + (Real.exp x)⁻¹) / 2)
      = (Real.exp x * Real.exp x - 1) / (Real.exp x * Real.exp x + 1) := by
    field_simp
  rw [this, hx]
  field_simp
  ring

end Main

end AntIsing
