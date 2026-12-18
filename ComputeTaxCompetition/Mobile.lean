import ComputeTaxCompetition.Core
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
namespace ComputeTaxCompetition
noncomputable section
open Finset
variable {T b C x M g G p a B : ℝ}

theorem conserve (n : ℕ) (r : Fin n → ℝ) (m d : ℝ) :
    ∑ i, (m + ∑ j, (r j - r i) / d) = (n : ℝ)*m := by
  have h : ∑ i, ∑ j, (r j - r i) / d = 0 := by
    have e : ∑ i, ∑ j, (r j - r i) / d = -(∑ i, ∑ j, (r j - r i) / d) := by
      conv => lhs; rw [sum_comm]
      rw [← sum_neg_distrib]
      apply sum_congr rfl
      intro i _
      rw [← sum_neg_distrib]
      apply sum_congr rfl
      intro j _
      ring
    linarith
  simp [sum_add_distrib,h]

theorem symmetric (t : 0 < T) (m : 0 < b) (c : b < C) :
    Best T (b+x) C x ↔ x = min T b := by
  constructor
  · intro h
    have u := h.2.1
    have e := (best_iff t (show 0 < b+x by linarith [h.1]) (m.trans c)).mp h
    unfold br at e
    rcases le_total T (max (b+x-C) ((b+x)/2)) with f|f
    · rw [min_eq_left f] at e
      rw [min_eq_left (show T ≤ b by rcases le_max_iff.mp f with l|l <;> linarith)]
      exact e
    rw [min_eq_right f] at e
    have l := le_max_right (b+x-C) ((b+x)/2)
    have j : x ≤ (b+x)/2 := (le_max_iff.mp e.le).resolve_left (by linarith)
    rw [min_eq_right (show b ≤ T by linarith)]
    linarith
  · rintro rfl
    have h := lt_min t m
    rw [best_iff t (by linarith) (m.trans c)]
    unfold br
    rcases le_total T b with l|l
    · rw [min_eq_left l, min_eq_left (le_max_of_le_right (by linarith))]
    rw [min_eq_right l, max_eq_right (by linarith), min_eq_right (by linarith)]
    ring

theorem receipts (m : 0 < b) (c : b < C) (r : ℝ) :
    (M/b)*pay (b+r) C r = M*r := by
  unfold pay
  rw [add_sub_cancel_right,min_eq_right c.le,max_eq_right m.le]
  field_simp

def rate (M g p T : ℝ) := min T (M*g/p)
theorem critical (m : 0 < M) (d : 0 < p) (h : G < M*T) :
    M*rate M g p T < G ↔ g < p*G/M^2 := by
  unfold rate
  rw [← lt_div_iff₀' m,min_lt_iff, or_iff_right (not_lt.mpr ((div_le_iff₀' m).mpr h.le)),
    div_lt_div_iff₀ d m,lt_div_iff₀ (pow_pos m 2)]
  constructor <;> intro e <;> linarith

theorem erosion (m : 0 < M) (d : 0 < p) (u : M*g/p < T) :
    M*T - M*rate M g p T = M*(T-M*g/p) ∧
    ∀ g' p' : ℝ, 0 < p' → g'*p < g*p' →
      M*T - M*rate M g p T < M*T - M*rate M g' p' T := by
  unfold rate
  rw [min_eq_right u.le]
  refine ⟨by ring,fun g' p' d' h => sub_lt_sub_left (mul_lt_mul_of_pos_left ?_ m) _⟩
  apply lt_of_le_of_lt (min_le_right _ _)
  rw [div_lt_div_iff₀ d' d]
  linarith [mul_lt_mul_of_pos_left h m]

theorem rivals {n n' : ℝ} (l : 0 < n) (h : n < n') :
    1-1/n < 1-1/n' := sub_lt_sub_left (one_div_lt_one_div_of_lt l h) _

theorem linearBound (m : 0 < M) (d : 0 < p) (f : 0 < g) (t : 0 < T) :
    0 < rate M g p T ∧ rate M g p T ≤ (M/p)*g := by
  exact ⟨lt_min t (by positivity), (min_le_right _ _).trans (by rw [div_mul_eq_mul_div])⟩

def hardware (p B a x : ℝ) := p*B*x*(1-a*x)
theorem anchor (h : 0 < a) (l : 0 ≤ p) (m : 0 < B) :
    (∀ r, hardware p B a r ≤ hardware p B a (1/(2*a))) ∧
    (G ≤ hardware p B a (1/(2*a)) ↔ 4*a*G/B ≤ p) := by
  unfold hardware
  constructor
  · intro r
    field_simp
    nlinarith only [mul_nonneg l (sq_nonneg (2*a*r-1))]
  rw [div_le_iff₀ m]
  field_simp
  constructor <;> intro e <;> linarith

theorem joint (m : 0 < M) (d : 0 < p) {H : ℝ} (v : G < H+M*T) :
    H+M*rate M g p T < G ↔ g < p*(G-H)/M^2 := by
  rw [← lt_sub_iff_add_lt']
  exact critical m d (by linarith)

theorem arbitrarilyLarge (m : 0 < M) (d : 0 < p) (v : G < M*T) (l : 0 < G) :
    ∃ f : ℝ, 0 < f ∧ M*rate M f p T < G := by
  exact ⟨p*G/M^2/2,by positivity,(critical m d v).mpr (half_lt_self (by positivity))⟩

def clip (w z : ℝ) := max (-w) (min w z)
theorem balanced (w z : ℝ) (l : 0 ≤ w) : clip w (-z) = -clip w z := by
  unfold clip
  rcases le_total w z with h|h
  · rw [min_eq_left h,max_eq_right (show -w ≤ w by linarith),min_eq_right (by linarith),
      max_eq_left (by linarith)]
  rw [min_eq_right h]
  rcases le_total (-w) z with f|f
  · rw [max_eq_right f,min_eq_right (by linarith),max_eq_right (by linarith)]
  rw [max_eq_left f,min_eq_left (by linarith),max_eq_right (by linarith),neg_neg]

theorem deviation (m : 0 < M) (d : 0 < p) (r z : ℝ) :
    z*(M+clip M (p*(r-z))) = p*pay (M/p+r) (2*(M/p)) z := by
  have e : M + clip M (p*(r-z)) = max 0 (min (2*M) (M+p*(r-z))) := by
    unfold clip
    rw [add_max,add_min,add_neg_cancel,two_mul]
  rw [e]
  unfold pay
  rw [mul_left_comm p, mul_max_of_nonneg _ _ d.le,mul_min_of_nonneg _ _ d.le,mul_zero,
    show p*(2*(M/p)) = 2*M by field_simp,
    show p*(M/p+r-z) = M+p*(r-z) by field_simp; ring]

theorem uniform (m : 0 < M) (d : 0 < p) (t : 0 < T) {H : ℝ} :
    (∀ f : ℝ, 0 < f → G ≤ H+M*rate M f p T) ↔ G ≤ H := by
  constructor
  · intro w
    by_contra! l
    let f := p*(G-H)/M^2/2
    have v : 0 < G-H := sub_pos.mpr l
    have r := w f (by unfold f; positivity)
    have u : rate M f p T ≤ M*f/p := min_le_right _ _
    have e : M*(M*f/p) = (G-H)/2 := by unfold f; field_simp
    linarith [mul_le_mul_of_nonneg_left u m.le]
  intro w f l
  exact w.trans (le_add_of_nonneg_right (mul_pos m (linearBound m d l t).1).le)

theorem vanishing (m : 0 < M) (d : 0 < p) (t : 0 < T) {ε : ℝ} (v : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ f : ℝ, 0 < f → f < δ →
      0 < rate M f p T ∧ rate M f p T < ε ∧ M*rate M f p T < ε := by
  refine ⟨min (ε*p/M) (ε*p/M^2),lt_min (by positivity) (by positivity),?_⟩
  intro f l u
  obtain ⟨i,j⟩ := lt_min_iff.mp u
  rw [lt_div_iff₀ m] at i
  rw [lt_div_iff₀ (pow_pos m 2)] at j
  have w : rate M f p T ≤ M*f/p := min_le_right _ _
  refine ⟨(linearBound m d l t).1,w.trans_lt ((div_lt_iff₀ d).mpr (by linarith)),?_⟩
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left w m.le)
  rw [← mul_div_assoc,div_lt_iff₀ d]
  linarith

theorem conservedClips (n : ℕ) (r : Fin n → ℝ) (m d w : ℝ) (l : 0 ≤ w) :
    ∑ i, (m + ∑ j, clip w ((r j - r i) / d)) = (n : ℝ)*m := by
  have e : ∑ i, ∑ j, clip w ((r j - r i) / d) =
      -(∑ i, ∑ j, clip w ((r j - r i) / d)) := by
    conv => lhs; rw [sum_comm]
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro j _
    rw [← balanced w _ l,← neg_div,neg_sub]
  have z : ∑ i, ∑ j, clip w ((r j - r i) / d) = 0 := by linarith
  simp [sum_add_distrib,z]
end
end ComputeTaxCompetition
