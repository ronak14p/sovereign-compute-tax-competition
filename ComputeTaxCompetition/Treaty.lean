import ComputeTaxCompetition.Core
import Mathlib.Algebra.Order.Archimedean.Real.Basic
namespace ComputeTaxCompetition
noncomputable section
def haven (h c : ℝ) := br 1 (h+1) (h+h*c)
def flow (h c : ℝ) := min c (max 0 ((1/h-1)/2))
def outside (h c : ℝ) := pay (h+1) (h+h*c) (haven h c) / h
def inside (n k h c : ℝ) := 1-(n-k)*flow h c/k
def friction (g β k n : ℝ) := g/(1-β*k/n)
variable {h j c n k g β G : ℝ}

theorem treatyBR (p : 0 < h) (u : 0 < c) (x : ℝ) :
    Best 1 (h+1) (h+h*c) x ↔ x = haven h c :=
  best_iff one_pos (by positivity) (by positivity)

theorem matchRate (p : 0 < h) (u : 0 < c) :
    haven h c = 1 ↔ 1 ≤ h := by
  unfold haven br
  have a := mul_pos p u
  constructor
  · intro e
    have w := le_max_iff.mp (e.ge.trans (min_le_right _ _))
    rcases w with l|l <;> linarith
  intro l
  exact min_eq_left (le_max_of_le_right (by linarith))

theorem havenRise (p : 0 < h) (l : h < j) (a : h < 1)
    (v : (1/h-1)/2 ≤ c) : haven h c < haven j c := by
  have w := (div_le_iff₀ p).mp (show 1/h ≤ 2*c+1 by linarith)
  unfold haven br
  rw [max_eq_right (by linarith : h+1-(h+h*c) ≤ (h+1)/2),min_eq_right (by linarith)]
  exact lt_min (by linarith) (lt_max_of_lt_right (by linarith))

theorem flowFormula (p : 0 < h) (u : 0 < c) :
    flow h c = min c ((1-haven h c)/h) ∧
    outside h c = haven h c*(1+flow h c) := by
  have a : 1-haven h c = min (h*c) (max 0 ((1-h)/2)) := by
    unfold haven br
    have b := mul_pos p u
    rcases le_total 1 h with t|t
    · rw [min_eq_left (le_max_of_le_right (by linarith)),max_eq_left (by linarith),
        min_eq_right b.le,sub_self]
    rw [max_eq_right (show 0 ≤ (1-h)/2 by linarith),min_eq_right (max_le (by linarith) (by linarith))]
    rcases le_total (h*c) ((1-h)/2) with e|e
    · rw [min_eq_left e,max_eq_left (by linarith)]
      ring
    rw [min_eq_right e,max_eq_right (by linarith)]
    ring
  have f : h*flow h c = 1-haven h c := by
    unfold flow
    rw [a,mul_min_of_nonneg _ _ p.le,mul_max_of_nonneg _ _ p.le,mul_zero,
      show h*((1/h-1)/2) = (1-h)/2 by field_simp]
  have w : flow h c ≤ c := min_le_left _ _
  have b : 0 ≤ flow h c := le_min u.le (le_max_left _ _)
  constructor
  · rw [← f,mul_div_cancel_left₀ _ p.ne',min_eq_right w]
  unfold outside pay
  rw [show h+1-haven h c = h+h*flow h c by linarith,
    min_eq_right (by nlinarith),max_eq_right (by positivity)]
  field_simp

theorem noLeak (u : 0 < c) (a : 1 ≤ h) : flow h c = 0 := by
  unfold flow
  have w := (div_le_iff₀ (show 0 < h by linarith)).mpr (show (1:ℝ) ≤ 1*h by linarith)
  rw [max_eq_left (by linarith), min_eq_right u.le]

theorem leakage (p : 0 < h) (l : h < j) (a : h < 1) (v : (1/h-1)/2 ≤ c) :
    flow j c < flow h c := by
  have e := one_div_lt_one_div_of_lt p l
  have t : 1 < 1/h := (lt_div_iff₀ p).mpr (by linarith)
  unfold flow
  rw [max_eq_right (show 0 ≤ (1/h-1)/2 by linarith),min_eq_right v]
  exact lt_of_le_of_lt (min_le_right _ _) (max_lt (by linarith) (by linarith))

theorem stable (p : 0 < j) (u : 0 < c) (l : j ≤ h) (a : 0 < k) (b : k ≤ n) :
    outside j c ≤ inside n k h c ↔ 1 ≤ j := by
  by_cases e : 1 ≤ j
  · rw [(flowFormula p u).2,(matchRate p u).mpr e,noLeak u e]
    unfold inside
    rw [noLeak u (e.trans l)]
    simp [e]
  have z := strictBR (T := 1) (A := j+1) (C := j+j*c) one_pos (by positivity)
    (by positivity) zero_le_one le_rfl (Ne.symm (mt (matchRate p u).mp e))
  have w : pay (j+1) (j+j*c) 1 = j := by
    unfold pay
    rw [add_sub_cancel_right,min_eq_right (by nlinarith),max_eq_right p.le,one_mul]
  rw [w] at z
  have v : 1 < outside j c := (lt_div_iff₀ p).mpr (by rw [one_mul]; exact z)
  have f : 0 ≤ flow h c := le_min u.le (le_max_left _ _)
  have r : inside n k h c ≤ 1 :=
    sub_le_self _ (div_nonneg (mul_nonneg (sub_nonneg.mpr b) f) a.le)
  exact iff_of_false (not_le.mpr (r.trans_lt v)) e

theorem weakStability (p : 0 < j) (u : 0 < c) (l : j ≤ h) (a : 0 < k) (b : k ≤ n) :
    (outside j c ≤ inside n k h c ↔ outside j c = 1 ∧ inside n k h c = 1) ∧
    inside n k h c ≤ outside j c ∧
    ∀ ε : ℝ, 0 < ε → inside n k h c - ε < outside j c := by
  have eq : outside j c ≤ inside n k h c → outside j c = 1 ∧ inside n k h c = 1 := by
    intro stay
    have e := (stable p u l a b).mp stay
    rw [(flowFormula p u).2, (matchRate p u).mpr e, noLeak u e]
    unfold inside
    rw [noLeak u (e.trans l)]
    simp
  have bound : inside n k h c ≤ outside j c := by
    rcases le_total (inside n k h c) (outside j c) with le | stay
    · exact le
    · rw [(eq stay).1, (eq stay).2]
  exact ⟨⟨eq, fun e => e.1.trans_le e.2.ge⟩, bound,
    fun _ cost => (sub_lt_self _ cost).trans_le bound⟩

theorem coverage (a : 0 < k) (b : 0 < n) (w : 0 < 1-β*k/n) :
    1 ≤ friction g β k n ↔ n*(1-g)/k ≤ β := by
  unfold friction
  rw [le_div_iff₀ w,div_le_iff₀ a]
  constructor
  · intro e
    linarith [(le_div_iff₀ b).mp (show 1-g ≤ β*k/n by linarith)]
  intro e
  linarith [(le_div_iff₀ b).mpr (show (1-g)*n ≤ β*k by linarith)]

theorem minimumSize (a : 1 < k) (b : 0 < β) :
    n*(1-g)/(k-1) ≤ β ↔ 1+n*(1-g)/β ≤ k := by
  rw [div_le_iff₀ (by linarith : 0 < k-1),← le_sub_iff_add_le',div_le_iff₀ b]
  constructor <;> intro e <;> linarith

theorem solvent (a : 0 < k) (u : 0 < c) (v : G < 1) :
    G ≤ inside n k h c ↔ n*flow h c/(1-G+flow h c) ≤ k := by
  have f : 0 ≤ flow h c := le_min u.le (le_max_left _ _)
  unfold inside
  rw [le_sub_comm,div_le_iff₀ a,div_le_iff₀ (by linarith : 0 < 1-G+flow h c)]
  constructor <;> intro e <;> linarith

theorem capacity (p : 0 < h) (u : 0 < c) (v : c ≤ (1/h-1)/2) :
    haven h c = 1-h*c ∧ flow h c = c := by
  have w := (le_div_iff₀ p).mp (show 2*c+1 ≤ 1/h by linarith)
  unfold haven br flow
  rw [max_eq_left (by linarith : (h+1)/2 ≤ h+1-(h+h*c)),
      min_eq_right (by nlinarith),min_eq_left (le_max_of_le_right v)]
  exact ⟨by ring,rfl⟩

theorem protection (p : 0 < g) (b : 0 < n) {x y : ℝ}
    (l : x < y) (r : y < n) : 0 < g/(1-y/n) ∧ g/(1-x/n) < g/(1-y/n) := by
  have e : y/n < 1 := (div_lt_iff₀ b).mpr (by linarith)
  have f := div_lt_div_of_pos_right l b
  exact ⟨div_pos p (by linarith),div_lt_div_of_pos_left p (by linarith) (by linarith)⟩

theorem enforcement (p : 0 < g) (u : 0 < c) (a : 1 < k) (r : k < n)
    (l : 0 < β) (v : β ≤ 1) :
    outside (friction g β (k-1) n) c ≤ inside n k (friction g β k n) c ↔
    1+n*(1-g)/β ≤ k := by
  have b : 0 < n := by linarith
  have d : β*k < n := by nlinarith
  have e : β*(k-1) < β*k := by linarith
  have f := protection p b e d
  have w : 0 < 1-β*(k-1)/n := sub_pos.mpr ((div_lt_iff₀ b).mpr (by linarith))
  exact (stable (div_pos p w) u f.2.le (by linarith) r.le).trans
    ((coverage (by linarith) b w).trans (minimumSize a l))

theorem source (p : 0 < g) (u : 0 < c) (a : 0 < k) (b : k ≤ n) :
    inside n k g c < outside g c ↔ g < 1 := by
  exact lt_iff_lt_of_le_iff_le (stable p u le_rfl a b)

theorem transition (p : 0 < g) (u : 0 < c) (a : 0 < k) (r : k < n)
    (v : β ≤ 1) :
    haven (friction g β k n) c = 1 ↔ n*(1-g)/k ≤ β := by
  have b := a.trans r
  have w : 0 < 1-β*k/n := sub_pos.mpr ((div_lt_iff₀ b).mpr (by nlinarith))
  exact (matchRate (div_pos p w) u).trans (coverage a b w)

theorem risingRegion (p : 0 < g) (a : 0 < k) (r : k < n)
    {δ : ℝ} (l : β < δ) (v : δ ≤ 1) (b : 0 ≤ β)
    (m : β < n*(1-g)/k) (w : 1 ≤ g*(1+2*c)) :
    haven (friction g β k n) c < haven (friction g δ k n) c ∧
    flow (friction g δ k n) c < flow (friction g β k n) c := by
  have t := a.trans r
  have z := protection p t (mul_lt_mul_of_pos_right l a) (show δ*k < n by nlinarith)
  have q : 0 < 1-β*k/n := sub_pos.mpr ((div_lt_iff₀ t).mpr (by nlinarith))
  have h : 0 < friction g β k n := div_pos p q
  have e : friction g β k n < 1 := lt_of_not_ge (mt (coverage a t q).mp m.not_ge)
  have f : g ≤ friction g β k n := (le_div_iff₀ q).mpr
    (mul_le_of_le_one_right p.le (sub_le_self _ (by positivity)))
  have i : 1/friction g β k n ≤ 1+2*c :=
    (div_le_iff₀ h).mpr (by nlinarith)
  exact ⟨havenRise h z.2 e (by linarith),leakage h z.2 e (by linarith)⟩

theorem stableCount {K : ℕ} (p : 0 < g) (u : 0 < c) (a : 2 ≤ K) (r : (K : ℝ) < n)
    (l : 0 < β) (v : β ≤ 1) :
    outside (friction g β (K-1 : ℝ) n) c ≤ inside n K (friction g β K n) c ↔
    max 2 ⌈1+n*(1-g)/β⌉₊ ≤ K := by
  have e : (2:ℝ) ≤ K := by exact_mod_cast a
  rw [enforcement p u (by linarith) r l v,max_le_iff,and_iff_right a,Nat.ceil_le]

theorem solventCount {K : ℕ} (a : 1 ≤ K) (u : 0 < c) (v : G < 1) :
    G ≤ inside n K g c ↔ max 1 ⌈n*flow g c/(1-G+flow g c)⌉₊ ≤ K := by
  have e : (1:ℝ) ≤ K := by exact_mod_cast a
  rw [solvent (by linarith) u v,max_le_iff,and_iff_right a,Nat.ceil_le]
end
end ComputeTaxCompetition
