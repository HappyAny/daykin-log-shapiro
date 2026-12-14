import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
namespace LogShapiro
open Set
set_option maxHeartbeats 1600000

def upper (s : ℝ) := (s-1)*(s+5)/(2*(2*s+1))
def gap (s : ℝ) := upper s - Real.log s
def slope (s : ℝ) := (s-1)^3/(s*(2*s+1)^2)

lemma differentiates {x : ℝ} (hx : 0 < x) : HasDerivAt gap (slope x) x := by
  have i := hasDerivAt_id' x
  have a := (i.sub_const 1).mul (i.add_const 5)
  have b := ((i.const_mul 2).add_const 1).const_mul 2
  have d := a.div b (by positivity)
  have e := d.sub (Real.hasDerivAt_log hx.ne')
  convert e using 1
  · funext z; rfl
  simp only [slope,Pi.mul_apply]
  norm_num
  field_simp
  ring

lemma log_le_upper {x : ℝ} (hx : 0 < x) : Real.log x ≤ upper x := by
  have hz : gap 1 = 0 := by norm_num [gap,upper]
  apply sub_nonneg.mp
  change 0 ≤ gap x
  rw [← hz]
  rcases le_total 1 x with h|h
  · have H : ∀ y ∈ Icc 1 x, 0 < y := fun y hy => lt_of_lt_of_le zero_lt_one hy.1
    have M : MonotoneOn gap (Icc 1 x) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun y hy =>
        (differentiates (H y hy)).continuousAt.continuousWithinAt)
        (fun y hy => (differentiates (H y (interior_subset hy))).differentiableAt.differentiableWithinAt) ?_
      intro y hy
      have hp := H y (interior_subset hy)
      have hsub : 0 ≤ y-1 := sub_nonneg.mpr (show y ∈ Icc 1 x from interior_subset hy).1
      rw [(differentiates hp).deriv]
      unfold slope
      positivity
    exact M (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h
  · have H : ∀ y ∈ Icc x 1, 0 < y := fun y hy => lt_of_lt_of_le hx hy.1
    have M : AntitoneOn gap (Icc x 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (fun y hy =>
        (differentiates (H y hy)).continuousAt.continuousWithinAt)
        (fun y hy => (differentiates (H y (interior_subset hy))).differentiableAt.differentiableWithinAt) ?_
      intro y hy
      have hp := H y (interior_subset hy)
      have hsub : y-1 ≤ 0 := sub_nonpos.mpr (show y ∈ Icc x 1 from interior_subset hy).2
      rw [(differentiates hp).deriv]
      unfold slope
      apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
      rw [show 3 = 2+1 by rfl, pow_succ]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hsub
    exact M (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h

def minor (t : ℝ) := t - 1 + 3*(t-1)^2/(2*(t+2))

/-- The same rational approximation works in the opposite direction at 1/t. -/
lemma entropy_bound {t : ℝ} (ht : 0 ≤ t) : minor t ≤ t * Real.log t := by
  rcases ht.eq_or_lt with he|hp
  · norm_num [← he, minor]
  have h := log_le_upper (inv_pos.mpr hp)
  rw [Real.log_inv] at h
  have hm := mul_le_mul_of_nonneg_left h hp.le
  have e : t * upper t⁻¹ = -minor t := by
    unfold upper minor
    field_simp
    ring
  rw [e] at hm
  linarith only [hm]

#print axioms log_le_upper
#print axioms entropy_bound
end LogShapiro
