import ComputeTaxCompetition.Mobile
import ComputeTaxCompetition.Haven
import ComputeTaxCompetition.Treaty
namespace ComputeTaxCompetition

theorem mobileExample :
    Best 1 (1/4+1/4) (2*(1/4)) (1/4) ∧
    rate 1 (1/5) (4/5) 1 = 1/4 ∧
    rate 1 (1/5) (4/5) 1 < 1/2 ∧
    rate 1 2 (4/5) 1 = 1 ∧
    pay (1/2) (1/2) 1 = 0 := by
  rw [symmetric (by norm_num) (by norm_num) (by norm_num)]
  norm_num [rate,pay,min_def,max_def]

theorem havenExample :
    (Best 1 (4/5+2/5) (4/5+1/5) (3/5) ∧ Best 1 (1/5+3/5) (4/5+1/5) (2/5)) ∧
    (3/5:ℝ)^2/(4/5) < (2/5:ℝ)^2/(1/5) ∧
    (Best (1/10) (4/5+1/10) (4/5+1/5) (1/10) ∧
     Best (1/10) (1/5+1/10) (4/5+1/5) (1/10)) := by
  rw [asymmetric (by norm_num) (by norm_num) (by norm_num),
    capped (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num [min_def]

theorem treatyExample :
    inside 5 3 (7/10) (1/4) = 6/7 ∧
    inside 5 3 (7/10) (1/4) < outside (7/10) (1/4) ∧
    outside (friction (7/10) (3/4) (3-1) 5) (1/4) ≤
      inside 5 3 (friction (7/10) (3/4) 3 5) (1/4) ∧
    haven (friction (7/10) (1/2) 3 5) (1/4) = 1 ∧
    haven (1/2) (1/4) = 7/8 ∧ haven (7/10) (1/4) = 17/20 ∧
    (9/10:ℝ) ≤ inside 5 4 (7/10) (1/4) := by
  rw [source (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    enforcement (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num [inside,flow,haven,friction,br,min_def,max_def]

theorem anchorExample :
    (∀ r, hardware (1/2) 4 1 r ≤ hardware (1/2) 4 1 (1/(2*1))) ∧
    hardware (1/2) 4 1 (1/2) = 1/2 ∧
    hardware (1/4) 4 1 (1/2)+3*rate 3 (1/100) (4/5) 1 = 29/80 ∧
    hardware (1/4) 4 1 (1/2)+3*rate 3 (1/100) (4/5) 1 < 1/2 := by
  refine ⟨(anchor (G := 1/2) (by norm_num) (by norm_num) (by norm_num)).1,?_⟩
  norm_num [hardware,rate,min_def]

theorem marginExample :
    haven (friction (7/10) 0 3 5) (1/4) < haven (friction (7/10) (1/4) 3 5) (1/4) ∧
    flow (friction (7/10) (1/4) 3 5) (1/4) < flow (friction (7/10) 0 3 5) (1/4) := by
  apply risingRegion <;> norm_num

theorem largeExample :
    rate 1000 (1/10000000) (4/5) 1 = 1/8000 ∧
    1000*rate 1000 (1/10000000) (4/5) 1 < 1 ∧
    (1:ℝ) < 1000*1 := by norm_num [rate,min_def]

theorem thresholdExample :
    (∀ f : ℝ, 0 < f → 1/2 ≤ hardware (1/2) 4 1 (1/2)+2*rate 2 f (4/5) 1) ∧
    (¬ ∀ f : ℝ, 0 < f → 1/2 ≤ hardware (1/4) 4 1 (1/2)+3*rate 3 f (4/5) 1) := by
  rw [uniform (by norm_num) (by norm_num) (by norm_num),
      uniform (by norm_num) (by norm_num) (by norm_num)]
  norm_num [hardware]

theorem exitExample :
    outside (friction (7/10) (1/2) 2 5) (1/4) = 225/224 ∧
    inside 5 3 (friction (7/10) (1/2) 3 5) (1/4) = 1 ∧
    max 2 ⌈1+5*(1-(7/10:ℝ))/(3/4)⌉₊ = 3 ∧
    max 1 ⌈5*flow (7/10) (1/4)/(1-9/10+flow (7/10) (1/4))⌉₊ = 4 := by
  norm_num [outside,friction,inside,flow,haven,br,pay,min_def,max_def]
  apply le_antisymm
  · rw [Nat.ceil_le]; norm_num
  change 3 < ⌈(75:ℝ)/22⌉₊
  rw [← not_le,Nat.ceil_le]
  norm_num
end ComputeTaxCompetition
