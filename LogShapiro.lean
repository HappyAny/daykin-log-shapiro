import LocalBound

noncomputable section
namespace LogShapiro
open Finset
set_option maxHeartbeats 1600000

/-- An admissible sequence repeats after n steps. The period need not be minimal. -/
structure Cycle (n : ℕ) (x : ℕ → ℝ) : Prop where
  length : 0 < n
  periodic : ∀ i, x (i+n) = x i
  nonneg : ∀ i, 0 ≤ x i
  adjacent : ∀ i, 0 < x i + x (i+1)

def R (x : ℕ → ℝ) (i : ℕ) := ratio (x i) (x (i+1)) (x (i+2))
def E (x : ℕ → ℝ) (i : ℕ) := (edge (x i) (x (i+1)))^2
def J (x : ℕ → ℝ) (i : ℕ) := flux (x i) (x (i+1))
def energy (n : ℕ) (x : ℕ → ℝ) := ∑ i ∈ range n, E x i
def entropy (n : ℕ) (x : ℕ → ℝ) := ∑ i ∈ range n, R x i * Real.log (R x i)

variable {n : ℕ} {x : ℕ → ℝ}

lemma shift (f : ℕ → ℝ) (h : f n = f 0) :
    ∑ i ∈ range n, f (i+1) = ∑ i ∈ range n, f i := by
  suffices (∑ i ∈ range n, f (i+1)) + f 0 = (∑ i ∈ range n, f i) + f 0 from
    add_right_cancel this
  rw [← sum_range_succ', sum_range_succ, h]

lemma shift_edge (h : Cycle n x) (f : ℝ → ℝ → ℝ) :
    f (x n) (x (n+1)) = f (x 0) (x 1) := by
  have h0 : x n = x 0 := by simpa using h.periodic 0
  rw [h0, Nat.add_comm n 1, h.periodic 1]

lemma ratio_nonneg (h : Cycle n x) (i : ℕ) : 0 ≤ R x i :=
  div_nonneg (mul_nonneg (by norm_num) (h.nonneg i)) (h.adjacent (i+1)).le

lemma energy_nonneg (n : ℕ) (x : ℕ → ℝ) : 0 ≤ energy n x :=
  sum_nonneg (fun _ _ => sq_nonneg _)

/-- The common quantitative inequality for the rational minorant. -/
theorem minor_sum (h : Cycle n x) :
    energy n x / 3 ≤ ∑ i ∈ range n, minor (R x i) := by
  have hj := shift (n := n) (J x) (shift_edge h flux)
  have he := shift (n := n) (E x) (shift_edge h (fun a b => (edge a b)^2))
  have H : ∑ i ∈ range n, (J x (i+1) - J x i + (E x i + E x (i+1))/6)
      ≤ ∑ i ∈ range n, minor (R x i) :=
    sum_le_sum fun i _ => local_bound (h.nonneg i) (h.nonneg (i+1))
      (h.nonneg (i+2)) (h.adjacent i) (h.adjacent (i+1))
  simp only [sum_add_distrib, sum_sub_distrib, div_eq_mul_inv, ← sum_mul, hj, he] at H
  unfold energy
  linarith only [H]

/-- A transfer principle that applies to any function above the minorant on the half-line. -/
theorem transfer (h : Cycle n x) (f : ℝ → ℝ) (hf : ∀ t : ℝ, 0 ≤ t → minor t ≤ f t) :
    energy n x / 3 ≤ ∑ i ∈ range n, f (R x i) :=
  (minor_sum h).trans (sum_le_sum fun i _ => hf _ (ratio_nonneg h i))

theorem entropy_stability (h : Cycle n x) : energy n x / 3 ≤ entropy n x :=
  transfer h (fun t => t * Real.log t) (fun _ ht => entropy_bound ht)

theorem daykin10 (h : Cycle n x) : 0 ≤ entropy n x :=
  le_trans (by have := energy_nonneg n x; positivity) (entropy_stability h)

theorem energy_zero_iff (h : Cycle n x) :
    energy n x = 0 ↔ ∀ i, x i = x 0 := by
  constructor
  · intro he
    have H := (sum_eq_zero_iff_of_nonneg
      (s := range n) (f := E x) (fun _ _ => sq_nonneg _)).mp he
    have aux : ∀ i < n, x (i+1) = x i := by
      intro i hi
      have hz := (sq_eq_zero_iff.mp (H i (mem_range.mpr hi)))
      exact (sub_eq_zero.mp ((div_eq_zero_iff.mp hz).resolve_right (h.adjacent i).ne')).symm
    have hn := h.length
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      by_cases hi : i < n
      · cases i with
        | zero => rfl
        | succ j => exact (aux j (by omega)).trans (ih j (by omega))
      · have heq : x i = x (i-n) := by
          simpa only [Nat.sub_add_cancel (le_of_not_gt hi)] using h.periodic (i-n)
        exact heq.trans (ih (i-n) (by omega))
  · intro he
    exact sum_eq_zero (fun i _ => by simp [E,edge,he i,he (i+1)])

lemma constant_ratio (h : Cycle n x) (he : ∀ i, x i = x 0) (i : ℕ) :
    R x i = 1 := by
  unfold R ratio
  have h0 := h.adjacent 0
  rw [he (0+1)] at h0
  rw [he i, he (i+1), he (i+2), two_mul, div_self h0.ne']

theorem daykin10_eq (h : Cycle n x) :
    entropy n x = 0 ↔ ∀ i, x i = x 0 := by
  constructor
  · intro hh
    exact (energy_zero_iff h).mp (by linarith only [energy_nonneg n x, entropy_stability h, hh])
  · intro he
    simp [entropy,constant_ratio h he]

#print axioms minor_sum
#print axioms transfer
#print axioms entropy_stability
#print axioms daykin10
#print axioms energy_zero_iff
#print axioms daykin10_eq
end LogShapiro
