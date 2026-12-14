import Blocks
import Tangent

noncomputable section
namespace LogShapiro
open Real Finset Filter Topology
set_option maxHeartbeats 3000000

/-- Any exponent that works on all cycles must pass the two-block test. -/
theorem required_exponent {p : ℝ} (hp : 1 ≤ p) (H : Universal p) : lower ≤ p := by
  apply bound_of_tangent hp
  intro z hz
  apply tangent hz
  intro k hk
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have he : exp z * exp (-(z/k))^k = 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add, show z + (k:ℝ) * -(z/k) = 0 by field_simp; ring,
      Real.exp_zero]
  exact Blocks.necessary (by linarith only [hp] : 0 < p) H (exp_pos z) (exp_pos _) he

theorem failure {p : ℝ} (hp : 1 ≤ p) (hlt : p < lower) :
    ∃ (n : ℕ) (x : ℕ → ℝ), Cycle n x ∧ powerSum n x p < (n : ℝ) := by
  by_contra! hn
  exact (not_le_of_gt hlt) (required_exponent hp hn)

theorem fails_seventeen_sixteenths :
    ∃ (n : ℕ) (x : ℕ → ℝ), Cycle n x ∧ powerSum n x (17/16) < (n : ℝ) :=
  failure (by norm_num) lower_gt

theorem sufficient {p : ℝ} (hp : 13/12 ≤ p) : Universal p := by
  intro n x h
  have he := energy_nonneg n x
  have hp' : 0 < p := by linarith only [hp]
  linarith only [power_stability h hp, mul_nonneg hp'.le he]

theorem higher {p q : ℝ} (hp : 1 ≤ p) (H : Universal p) (hpq : p ≤ q) : Universal q := by
  intro n x h
  have hp' : 0 < p := by linarith only [hp]
  have hq : 1 ≤ q/p := (one_le_div hp').mpr hpq
  have hk (i : ℕ) : q/p * ((R x i)^p-1) ≤ (R x i)^q-1 := by
    have hr := ratio_nonneg h i
    have h0 := Real.rpow_nonneg hr p
    have h1 := one_add_mul_self_le_rpow_one_add
      (show -1 ≤ (R x i)^p - 1 by linarith only [h0]) hq
    rw [show 1 + ((R x i)^p-1) = (R x i)^p by ring, ← Real.rpow_mul hr,
      show p*(q/p) = q by field_simp] at h1
    linarith only [h1]
  have hs := sum_le_sum (s := range n) (fun i _ => hk i)
  rw [← mul_sum, sum_sub_distrib, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one] at hs
  have hm := mul_nonneg (show 0 ≤ q/p by linarith only [hq]) (sub_nonneg.mpr (H n x h))
  unfold powerSum at hm ⊢
  linarith only [hs,hm]

def exponents : Set ℝ := {p | 1 ≤ p ∧ Universal p}
def threshold : ℝ := sInf exponents

theorem threshold_bounds : lower ≤ threshold ∧ threshold ≤ 13/12 := by
  have hr : (13/12:ℝ) ∈ exponents := ⟨by norm_num, sufficient (le_refl _)⟩
  have hl : ∀ p ∈ exponents, lower ≤ p := fun _ hp => required_exponent hp.1 hp.2
  exact ⟨le_csInf ⟨_,hr⟩ hl, csInf_le ⟨lower, fun _ hp => hl _ hp⟩ hr⟩

theorem threshold_iff {p : ℝ} (hp : 1 ≤ p) : Universal p ↔ threshold ≤ p := by
  have hb : BddBelow exponents := ⟨1,fun _ h => h.1⟩
  have hθ : 1 ≤ threshold := by linarith only [threshold_bounds.1,lower_gt]
  refine ⟨fun H => csInf_le hb (show p ∈ exponents from ⟨hp,H⟩),fun ht => ?_⟩
  apply higher hθ _ ht
  intro n x h
  have he : ∀ q, threshold < q → (n : ℝ) ≤ powerSum n x q := by
    intro q hq
    obtain ⟨r,hr,hrq⟩ := exists_lt_of_csInf_lt
      (show exponents.Nonempty from ⟨(13/12:ℝ),by norm_num [exponents]; exact sufficient (le_refl _)⟩) hq
    exact higher hr.1 hr.2 hrq.le n x h
  have hc : ContinuousAt (fun q : ℝ => powerSum n x q) threshold := by
    suffices aux : ∀ m : ℕ, ContinuousAt (fun q : ℝ => powerSum m x q) threshold from aux n
    intro m
    induction m with
    | zero =>
      simp only [powerSum,range_zero,sum_empty]
      exact continuousAt_const
    | succ m ih =>
      simp only [powerSum,sum_range_succ]
      exact ih.add (continuousAt_const.rpow continuousAt_id (Or.inr (by linarith only [hθ])))
  apply ge_of_tendsto (hc.continuousWithinAt (s := Set.Ioi threshold))
  filter_upwards [self_mem_nhdsWithin] with q hq
  exact he q hq

#print axioms required_exponent
#print axioms fails_seventeen_sixteenths
#print axioms threshold_bounds
#print axioms threshold_iff
end LogShapiro
