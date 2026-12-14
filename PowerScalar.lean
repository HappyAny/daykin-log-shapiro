import Scalar
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

noncomputable section
namespace LogShapiro
set_option maxHeartbeats 12000000

def powerMinor (t : ℝ) := t-1 + (t-1)^2/(14*(t+1))
def remainderPoly (z : ℝ) :=
  168*z^23 + 141*z^22 + 114*z^21 + 87*z^20 + 60*z^19 + 33*z^18 + 6*z^17
  - 21*z^16 - 48*z^15 - 75*z^14 - 102*z^13 - 129*z^12 + 12*z^11 + 11*z^10
  + 10*z^9 + 9*z^8 + 8*z^7 + 7*z^6 + 6*z^5 + 5*z^4 + 4*z^3 + 3*z^2 + 2*z + 1

lemma remainder_nonneg {z : ℝ} (hz : 0 ≤ z) : 0 ≤ remainderPoly z := by
  rcases hz.eq_or_lt with he|hp
  · norm_num [← he,remainderPoly]
  rcases le_total z (6/7) with h|h
  · have aux (w : ℝ) (hw : 0 ≤ w) : 0 ≤ remainderPoly (6/(7+w)) := by
      unfold remainderPoly
      field_simp
      ring_nf
      positivity
    have hw : 0 ≤ (6-7*z)/z := div_nonneg (by linarith) hp.le
    have hi : 6/(7+(6-7*z)/z) = z := by
      rw [div_eq_iff (by positivity : (7+(6-7*z)/z) ≠ 0)]
      field_simp
      ring
    rw [← hi]
    exact aux _ hw
  · have aux (w : ℝ) (hw : 0 ≤ w) : 0 ≤ remainderPoly (w + 6/7) := by
      unfold remainderPoly
      ring_nf
      positivity
    simpa only [sub_add_cancel] using aux (z-6/7) (sub_nonneg.mpr h)

lemma base_power_bound {t : ℝ} (ht : 0 ≤ t) :
    powerMinor t ≤ 12/13 * (t^(13/12 : ℝ)-1) := by
  let z := t^((↑(12:ℕ) : ℝ)⁻¹)
  have hz : 0 ≤ z := Real.rpow_nonneg ht _
  have h4 : z^12 = t := Real.rpow_inv_natCast_pow ht (by decide)
  have h5 : t^(13/12 : ℝ) = z^13 := by
    rw [show (13/12 : ℝ) = (↑(12:ℕ) : ℝ)⁻¹ * ↑(13:ℕ) by norm_num,Real.rpow_mul_natCast ht]
  have h : 12/13 * (t^(13/12 : ℝ)-1) - powerMinor t =
      (z-1)^2 * remainderPoly z / (182*(t+1)) := by
    rw [h5, ← h4]
    unfold powerMinor remainderPoly
    field_simp
    ring
  apply sub_nonneg.mp
  rw [h]
  exact div_nonneg (mul_nonneg (sq_nonneg _) (remainder_nonneg hz)) (by positivity)

lemma power_bound {p t : ℝ} (hp : 13/12 ≤ p) (ht : 0 ≤ t) :
    p * powerMinor t ≤ t^p - 1 := by
  have ht' := Real.rpow_nonneg ht (13/12 : ℝ)
  have h := one_add_mul_self_le_rpow_one_add
    (show -1 ≤ t^(13/12 : ℝ) - 1 by linarith only [ht'])
    (show 1 ≤ 12*p/13 by linarith only [hp])
  rw [show (1:ℝ) + (t^(13/12 : ℝ) - 1) = t^(13/12 : ℝ) by ring,
    ← Real.rpow_mul ht, show (13/12:ℝ) * (12*p/13) = p by ring] at h
  linarith only [h, mul_le_mul_of_nonneg_left (base_power_bound ht) (show 0 ≤ p by linarith only [hp])]

#print axioms base_power_bound
#print axioms power_bound
end LogShapiro
