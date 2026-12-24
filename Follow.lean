module

public import Torus
public import Criterion
@[expose] public section

/-! # An ant that passes the test follows the Ising map

The criterion compares a steady law with uniform counting, and the torus law says what uniform counting
gives. Together they give the share of time at each square. -/

set_option autoImplicit false

open Finset

namespace AntIsing.Sampling

open Torus

variable {M N a : ℕ}

/-- In `RᵃLL` the marked phase is the last one. -/
theorem word_mark (a : ℕ) : parityMark (word a) = fun k => decide (k = Fin.last (a + 1)) := by
  funext k
  have hk := k.isLt
  simp only [parityMark, word, decide_eq_true_eq]
  by_cases h : k = Fin.last (a + 1)
  · have e : ({j : Fin (a + 2) | j < k ∧ a ≤ j.val} : Finset _) = {⟨a, by omega⟩} := by
      ext j
      have := j.isLt
      simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff, Fin.lt_def, h, Fin.val_last]
      omega
    rw [e]; simp [h]
  · have e : ({j : Fin (a + 2) | j < k ∧ a ≤ j.val} : Finset _) = ∅ := by
      ext j
      rw [Fin.ext_iff, Fin.val_last] at h
      simp only [mem_filter, mem_univ, true_and, Fin.lt_def, notMem_empty, iff_false]
      omega
    rw [e]; simp [h]

theorem word_count (a : ℕ) : markCount (parityMark (word a)) = 1 := by
  rw [word_mark, markCount]
  simp only [decide_eq_true_eq, filter_eq', mem_univ, ite_true, card_singleton]

theorem parity_iff (d : ℕ) (P Q : Prop) [Decidable P] :
    (d % 2 = 1 ↔ ¬(Q ↔ P)) ↔ ((d + if P then 1 else 0) % 2 = 1 ↔ Q) := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ] <;> omega

variable [NeZero M] [NeZero N]

omit [NeZero M] [NeZero N] in
/-- The two ways to state the sector agree. -/
theorem sector_iff (s : State M N a) :
    InSector (visible s) ↔ Torus.InSector (parityMark (word a)) Torus.home s := by
  rw [word_mark]
  refine and_congr Iff.rfl (forall_congr' fun q => imp_congr_right fun _ => ?_)
  have e : markedCorners (fun k => decide (k = Fin.last (a + 1))) s.1 q = degree (visible s).1 q := rfl
  have f : face (visible s).2.1 (visible s).2.2 = face s.2.1 s.2.2 := rfl
  have h : (Torus.home : Square M N).1 = (0, 0) := rfl
  rw [e, f, h, Nat.odd_iff]
  exact parity_iff _ _ _

/-- The probability of an event under uniform counting, as a sum. -/
theorem sum_uniform (P : State M N a → Prop) [DecidablePred P] :
    ∑ s with P s, uniform M N a s = Torus.prob (parityMark (word a)) Torus.home P := by
  classical
  have e (s : State M N a) : uniform M N a s =
      if Torus.InSector (parityMark (word a)) Torus.home s then
        1 / (#{t : State M N a | Torus.InSector (parityMark (word a)) Torus.home t} : ℝ) else 0 := by
    unfold uniform; simp only [sector_iff]
  rw [sum_congr rfl fun s _ => e s, ← sum_filter, sum_const, nsmul_eq_mul, mul_one_div, filter_filter]
  unfold Torus.prob
  congr! 4
  exact and_comm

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
  have v := (criterion hM hN ha h).mpr rate
  have see (μ : State M N a → ℝ) : ∑ s with face s.2.1 s.2.2 = q.1, μ s
      = ∑ X : Visible M N, visibleLaw μ X * if face X.2.1 X.2.2 = q.1 then 1 else 0 := by
    rw [sum_visible, sum_filter]
    exact sum_congr rfl fun s _ => by rw [mul_ite, mul_one, mul_zero]; rfl
  rw [see, v, ← see, sum_uniform]
  refine square_law hM hN ?_ ?_ Torus.home q
  · rw [word_count]; omega
  · rw [word_count, hK]; push_cast; ring

end AntIsing.Sampling
