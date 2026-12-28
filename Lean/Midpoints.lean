module
public import Reduction
namespace Multipartite
open Finset Filter Classical
@[expose] public section
noncomputable section
variable {r n m : ℕ}

open Formula
def mid (m j : ℕ) := ((j:ℝ)+1/2)/m
def stepAt (m : ℕ) (x : ℝ) (j : ℕ) : ℝ := if mid m j < x then 1 else 0

theorem midpointCount {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (hm : 0 < m) :
    |(∑ j ∈ range m,stepAt m x j)-(m:ℝ)*x| ≤ 1/2 := by
  let U := (range m).filter (fun j => mid m j < x)
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  have he : (∑ j ∈ range m,stepAt m x j) = (U.card : ℝ) := by
    unfold stepAt U; rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [he,abs_le]
  constructor
  · by_contra! h
    have hc : U.card < m := by
      have hi : (U.card:ℝ) < m := by nlinarith
      exact_mod_cast hi
    have hsub : range (U.card+1) ⊆ U := by
      intro j hj
      have hj' := mem_range.mp hj
      have h1 : (j:ℝ) ≤ U.card := by exact_mod_cast (show j ≤ U.card by omega)
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),(div_lt_iff₀ hp).mpr (by linarith)⟩
    have hh := card_le_card hsub; rw [card_range] at hh; omega
  · by_contra! h
    have hsub : U ⊆ range (U.card-1) := by
      intro j hj
      have hj' := (div_lt_iff₀ hp).mp (mem_filter.mp hj).2
      have hh : (j:ℝ)+1 < U.card := by linarith
      have hk : j+1 < U.card := by exact_mod_cast hh
      exact mem_range.mpr (by omega)
    have hh := card_le_card hsub; rw [card_range] at hh
    have hz : U.card = 0 := by omega
    rw [hz,Nat.cast_zero] at h; nlinarith

structure SharpProfile (m : ℕ) (x : ℝ) (P : ℕ → ℝ) : Prop where
  bounds : ∀ j < m,0 ≤ P j ∧ P j ≤ 1
  low : ∀ j < m,x ≤ mid m j → P j ≤ 1/(m:ℝ)
  high : ∀ j < m,mid m j ≤ x-1/(m:ℝ) → 1-1/(m:ℝ) ≤ P j

theorem profileCost {P : ℕ → ℝ} {x : ℝ} (h : SharpProfile m x P) (hm : 0 < m) :
    ∑ j ∈ range m,|P j-stepAt m x j| ≤ 2 := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  let U := (range m).filter (fun j => x-1/(m:ℝ) < mid m j ∧ mid m j < x)
  have hsub (i j : ℕ) (hi : i ∈ U) (hj : j ∈ U) : i ≤ j := by
    have h1 := (div_lt_iff₀ hp).mp (mem_filter.mp hi).2.2
    have h2 := (lt_div_iff₀ hp).mp (mem_filter.mp hj).2.1
    rw [sub_mul,div_mul_cancel₀ _ hp.ne'] at h2
    have h3 : (i:ℝ) < j+1 := by linarith
    have h4 : i < j+1 := by exact_mod_cast h3
    omega
  have hc : U.card ≤ 1 := card_le_one.mpr fun i hi j hj => le_antisymm (hsub i j hi hj) (hsub j i hj hi)
  have hpt (j : ℕ) (hj : j ∈ range m) : |P j-stepAt m x j| ≤
      1/(m:ℝ)+(if j ∈ U then 1 else 0) := by
    have hj' := mem_range.mp hj
    obtain ⟨ha,hb⟩ := h.bounds j hj'
    have hnn : 0 ≤ 1/(m:ℝ) := (div_pos zero_lt_one hp).le
    unfold stepAt
    by_cases ht : mid m j < x
    · rw [ite_eq_left ht,abs_of_nonpos (by linarith : P j-1 ≤ 0)]
      split
      · linarith
      next hn =>
        have hu : mid m j ≤ x-1/(m:ℝ) := le_of_not_gt fun hh => hn (mem_filter.mpr ⟨hj,hh,ht⟩)
        linarith [h.high j hj' hu]
    · rw [ite_eq_right ht,sub_zero,abs_of_nonneg ha]
      split <;> linarith [h.low j hj' (le_of_not_gt ht)]
  refine (sum_le_sum hpt).trans ?_
  have he : ((range m).filter fun j => j ∈ U) = U := by ext; simp [U]
  rw [sum_add_distrib,← sum_filter,he,sum_const,sum_const,card_range,nsmul_eq_mul,nsmul_eq_mul,
    mul_div_cancel₀ _ hp.ne']
  linarith [show (U.card:ℝ) ≤ 1 by exact_mod_cast hc]

theorem stepDiff (m : ℕ) (x y : ℝ) (j : ℕ) :
    (stepAt m x j-stepAt m y j)^2 = |stepAt m x j-stepAt m y j| := by
  unfold stepAt; split <;> split <;> norm_num

theorem stepSum {x y : ℝ} (hm : 0 < m) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hy : y ∈ Set.Icc (0:ℝ) 1) :
    abs ((∑ j ∈ range m,(stepAt m x j-stepAt m y j)^2)-(m:ℝ)*|x-y|) ≤ 1 := by
  have ax := abs_le.mp (midpointCount hx.1 hx.2 hm)
  have ay := abs_le.mp (midpointCount hy.1 hy.2 hm)
  simp_rw [stepDiff]
  have mono (a b : ℝ) (h : a ≤ b) (j : ℕ) : stepAt m a j ≤ stepAt m b j := by
    unfold stepAt; split <;> split <;> linarith
  rcases le_total x y with h|h
  · simp_rw [abs_of_nonpos (sub_nonpos.mpr (mono x y h _)),abs_of_nonpos (sub_nonpos.mpr h),
      neg_sub,sum_sub_distrib]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · simp_rw [abs_of_nonneg (sub_nonneg.mpr (mono y x h _)),abs_of_nonneg (sub_nonneg.mpr h),
      sum_sub_distrib]
    exact abs_le.mpr ⟨by linarith,by linarith⟩


theorem squareCost {a b c d : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1)
    (hc : 0 ≤ c ∧ c ≤ 1) (hd : 0 ≤ d ∧ d ≤ 1) :
    |(a-b)^2-(c-d)^2| ≤ 2*(|a-c|+|b-d|) := by
  rw [show (a-b)^2-(c-d)^2 = (a-b+c-d)*((a-c)-(b-d)) by ring,abs_mul]
  exact mul_le_mul (abs_le.mpr ⟨by linarith,by linarith⟩) (abs_sub _ _) (abs_nonneg _) (by norm_num)

theorem midpointComparison {x y : ℝ} {P Q : ℕ → ℝ} (hm : 0 < m)
    (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (ha : SharpProfile m x P) (hb : SharpProfile m y Q) :
    abs ((∑ j ∈ range m,(P j-Q j)^2)-(m:ℝ)*|x-y|) ≤ 9 := by
  let a := ∑ j ∈ range m,(stepAt m x j-stepAt m y j)^2
  have hr (t : ℝ) (j : ℕ) : 0 ≤ stepAt m t j ∧ stepAt m t j ≤ 1 := by
    unfold stepAt; split <;> norm_num
  have h : abs ((∑ j ∈ range m,(P j-Q j)^2)-a) ≤ 8 := by
    unfold a; rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun j hj =>
      squareCost (ha.bounds j (mem_range.mp hj)) (hb.bounds j (mem_range.mp hj))
        (hr x j) (hr y j))).trans ?_)
    rw [← mul_sum,sum_add_distrib]
    linarith [profileCost ha hm,profileCost hb hm]
  exact (abs_sub_le _ a _).trans (by linarith [stepSum hm hx hy])

def ProfileAccuracy : Prop := ∀ r n : ℕ,3 ≤ r → r ≤ n → ∀ t : ℝ, 0 ≤ t → t < 1 →
    (0 ≤ profile r n t ∧ profile r n t ≤ 1) ∧
    (W r n ≤ t → profile r n t ≤ 1/(n:ℝ)) ∧
    (t ≤ W r n-1/(n:ℝ) → 1-1/(n:ℝ) ≤ profile r n t)

theorem sharpOnGrid (hp : ProfileAccuracy) (hr : 3 ≤ r) (h : r ≤ m) (hn : m ≤ n) :
    SharpProfile m (W r n) (fun j => profile r n (mid m j)) := by
  have hm : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hle := one_div_le_one_div_of_le hm (show (m:ℝ) ≤ n by exact_mod_cast hn)
  have hpt (j : ℕ) (hj : j < m) := hp r n hr (h.trans hn) (mid m j)
    (div_nonneg (add_nonneg (Nat.cast_nonneg j) (by norm_num)) hm.le)
    ((div_lt_one hm).mpr (by linarith [show (j:ℝ)+1 ≤ m by exact_mod_cast hj]))
  refine ⟨fun j hj => (hpt j hj).1,fun j hj h1 => ((hpt j hj).2.1 h1).trans hle,?_⟩
  intro j hj h1
  exact (sub_le_sub_left hle _).trans ((hpt j hj).2.2 (by linarith))

theorem momentOfProfile (hp : ProfileAccuracy) : MomentBound := by
  intro m r hm hr h
  have hn : m ≤ m^2 := by nlinarith
  exact (midpointComparison (show 0 < m by omega) (W_bounds r (m^2)) (W_bounds r m)
    (sharpOnGrid hp hr h hn) (sharpOnGrid hp hr h le_rfl)).trans (by norm_num)

#print axioms midpointComparison
#print axioms momentOfProfile
end
end
end Multipartite
