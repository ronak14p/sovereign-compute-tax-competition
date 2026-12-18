import ComputeTaxCompetition.Core
namespace ComputeTaxCompetition
variable {L S T x y : ℝ}
theorem asymmetric (s : 0 < S) (h : S < L) (t : L ≤ T) :
    Best T (L+y) (L+S) x ∧ Best T (S+x) (L+S) y ↔
    x = (2*L+S)/3 ∧ y = (L+2*S)/3 := by
  have tp : 0 < T := by linarith
  have c : 0 < L+S := by linarith
  constructor
  · rintro ⟨u,v⟩
    have xp := u.1
    have yp := v.1
    have i := (best_iff tp (by linarith) c).mp u
    have j := (best_iff tp (by linarith) c).mp v
    unfold br at i j
    have a := le_max_iff.mp (i.le.trans (min_le_right _ _))
    have b := le_max_iff.mp (j.le.trans (min_le_right _ _))
    have xl : x ≤ L := by rcases a with p|p <;> rcases b with q|q <;> linarith
    rw [max_eq_right (by linarith),min_eq_right (by linarith)] at j
    rw [max_eq_right (by linarith),min_eq_right (by linarith)] at i
    constructor <;> linarith
  · rintro ⟨rfl,rfl⟩
    rw [best_iff tp (by linarith) c,best_iff tp (by linarith) c]
    unfold br
    constructor <;> rw [max_eq_right (by linarith), min_eq_right (by linarith)] <;> ring

theorem advantage (s : 0 < S) (h : S < L)
    (i : x = (2*L+S)/3) (j : y = (L+2*S)/3) :
    y < x ∧ S+x-y > S ∧ x < L ∧ x-2*L/3 = S/3 ∧
    pay (L+y) (L+S) x = x^2 ∧ pay (S+x) (L+S) y = y^2 ∧
    x^2/L < y^2/S := by
  refine ⟨by linarith,by linarith,by linarith,by linarith,?_,?_,?_⟩
  · unfold pay
    rw [show L+y-x = x by linarith,min_eq_right (by linarith),max_eq_right (by linarith),sq]
  · unfold pay
    rw [show S+x-y = y by linarith,min_eq_right (by linarith),max_eq_right (by linarith),sq]
  rw [div_lt_div_iff₀ (s.trans h) s,i,j]
  have lp := s.trans h
  nlinarith only [mul_pos (sub_pos.mpr h) (show 0 < L^2+L*S+S^2 by positivity)]

theorem capped (s : 0 < S) (h : S < L) (t : 0 < T) (q : T ≤ L) :
    Best T (L+y) (L+S) x ∧ Best T (S+x) (L+S) y ↔
    x = min T ((2*L+S)/3) ∧ y = min T ((S+x)/2) := by
  have c : 0 < L+S := by linarith
  constructor
  · rintro ⟨u,v⟩
    have xp := u.1
    have xt := u.2.1
    have yp := v.1
    have yt := v.2.1
    have i := (best_iff t (by linarith) c).mp u
    have j := (best_iff t (by linarith) c).mp v
    unfold br at i j
    rw [max_eq_right (by linarith)] at i j
    refine ⟨?_,j⟩
    rcases le_total T ((S+x)/2) with a|a
    · rw [min_eq_left a] at j
      rw [min_eq_left (by linarith)] at i
      rw [min_eq_left (by linarith)]
      exact i
    rw [min_eq_right a] at j
    rcases le_total T ((L+y)/2) with b|b
    · rw [min_eq_left b] at i
      rw [min_eq_left (by linarith)]
      exact i
    rw [min_eq_right b] at i
    rw [min_eq_right (by linarith)]
    linarith
  · rintro ⟨i,j⟩
    have xp : 0 < x := i.symm ▸ lt_min t (by linarith)
    have yp : 0 < y := j.symm ▸ lt_min t (by linarith)
    have xt := i.le.trans (min_le_left _ _)
    have yt := j.le.trans (min_le_left _ _)
    rw [best_iff t (by linarith) c,best_iff t (by linarith) c]
    unfold br
    rw [max_eq_right (by linarith),max_eq_right (by linarith)]
    refine ⟨?_,j⟩
    rcases le_total T ((2*L+S)/3) with a|a
    · rw [min_eq_left a] at i
      have w : 2*T-L ≤ y := j.ge.trans' (le_min (by linarith) (by linarith))
      rw [min_eq_left (by linarith)]
      exact i
    rw [min_eq_right a] at i
    rw [min_eq_right (by linarith)] at j
    rw [min_eq_right (by linarith)]
    linarith

theorem undercut (h : S < L) (i : x = min T ((2*L+S)/3))
    (j : y = min T ((S+x)/2)) : y < x ↔ S < T := by
  rw [j,min_lt_iff,or_iff_right (not_lt.mpr (i.le.trans (min_le_left _ _)))]
  have e : (S+x)/2 < x ↔ S < x := by constructor <;> intro f <;> linarith
  rw [e,i,lt_min_iff,and_iff_left (by linarith : S < (2*L+S)/3)]

theorem constrainedPremium (s : 0 < S) (l : S < T) (q : T ≤ (2*L+S)/3)
    (j : y = (S+T)/2) :
    pay (L+y) (L+S) T / L < pay (S+T) (L+S) y / S := by
  have lp : 0 < L := by linarith
  unfold pay
  rw [show S+T-y = y by linarith,min_eq_right (show L+y-T ≤ L+S by linarith),
    min_eq_right (show y ≤ L+S by linarith),max_eq_right (by linarith),
    max_eq_right (by linarith)]
  have e : y*y/S - T*(L+y-T)/L = (T-S)^2/(4*S)+T*(T-S)/(2*L) := by
    rw [j]
    field_simp
    ring
  have t := s.trans l
  have d := sub_pos.mpr l
  exact sub_pos.mp (e.symm ▸ (by positivity : 0 < (T-S)^2/(4*S)+T*(T-S)/(2*L)))
end ComputeTaxCompetition
