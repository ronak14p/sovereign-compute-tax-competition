import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace ComputeTaxCompetition
noncomputable section
def pay (A C x : ℝ) := x * max 0 (min C (A-x))
def br (T A C : ℝ) := min T (max (A-C) (A/2))
def Best (T A C x : ℝ) := 0 ≤ x ∧ x ≤ T ∧ ∀ z : ℝ, 0 ≤ z → z ≤ T → pay A C z ≤ pay A C x

variable {T A C x z : ℝ}

theorem feasible (t : 0 < T) (a : 0 < A) : 0 < br T A C ∧ br T A C ≤ T :=
  ⟨lt_min t (lt_max_of_lt_right (by linarith)), min_le_left _ _⟩

theorem strictBR (t : 0 < T) (a : 0 < A) (c : 0 < C)
    (hz : 0 ≤ z) (zt : z ≤ T) (ne : z ≠ br T A C) :
    pay A C z < pay A C (br T A C) := by
  let r := br T A C
  have rp : 0 < r := (feasible t a).1
  have ra : r < A := lt_of_le_of_lt (min_le_right _ _) (max_lt (by linarith) (by linarith))
  change pay A C z < pay A C r
  unfold pay
  rw [max_eq_right (le_min c.le (sub_nonneg.mpr ra.le))]
  by_cases h : A ≤ z
  · rw [max_eq_left ((min_le_right C (A-z)).trans (sub_nonpos.mpr h)), mul_zero]
    exact mul_pos rp (lt_min c (by linarith))
  rw [max_eq_right (le_min c.le (by linarith))]
  rcases lt_or_gt_of_ne ne with l|l
  · change z < r at l
    by_cases u : r ≤ A-C
    · rw [min_eq_left (show C ≤ A-r by linarith)]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (min_le_left _ _) hz)
        (mul_lt_mul_of_pos_right l c)
    have v : r ≤ A/2 := by
      have w : r ≤ max (A-C) (A/2) := min_le_right _ _
      exact (le_max_iff.mp w).resolve_left u
    rw [min_eq_right (show A-r ≤ C by linarith)]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (min_le_right _ _) hz)
    nlinarith [mul_pos (sub_pos.mpr l) (show 0 < A-r-z by linarith)]
  · change r < z at l
    have w : max (A-C) (A/2) ≤ r := by
      have m : max (A-C) (A/2) < z := (min_lt_iff.mp l).resolve_left (not_lt.mpr zt)
      exact le_min (m.le.trans zt) le_rfl
    obtain ⟨u,v⟩ := max_le_iff.mp w
    rw [min_eq_right (show A-r ≤ C by linarith)]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (min_le_right _ _) hz)
    nlinarith [mul_pos (sub_pos.mpr l) (show 0 < z+r-A by linarith)]

theorem best_iff (t : 0 < T) (a : 0 < A) (c : 0 < C) :
    Best T A C x ↔ x = br T A C := by
  obtain ⟨p,q⟩ := feasible (C := C) t a
  constructor
  · rintro ⟨l,u,h⟩
    by_contra n
    exact (strictBR t a c l u n).not_ge (h _ p.le q)
  · rintro rfl
    refine ⟨p.le,q,fun y l u => ?_⟩
    rcases eq_or_ne y (br T A C) with rfl|n
    · exact le_rfl
    exact (strictBR t a c l u n).le

theorem curvature (u v w : ℝ) :
    (w*u+(1-w)*v)*(A-(w*u+(1-w)*v)) -
    (w*(u*(A-u))+(1-w)*(v*(A-v))) = w*(1-w)*(u-v)^2 := by ring
end
end ComputeTaxCompetition
