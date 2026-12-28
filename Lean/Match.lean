module
public import Moments
namespace Multipartite
open Finset Filter Classical
@[expose] public section
noncomputable section
variable {r n m : ℕ}

open Formula Real

theorem rootBound (hm : 64 ≤ m) : (m:ℝ) ≤ (1+1/√(m:ℝ))^m := by
  have hm0 : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hx := Real.sqrt_pos.2 hm0
  have hs := Real.sq_sqrt hm0.le
  have hx8 : 8 ≤ √(m:ℝ) := by nlinarith [show (64:ℝ) ≤ m by exact_mod_cast hm]
  have hl := log_le_sub_one_of_pos (div_pos hx (show (0:ℝ) < 4 by norm_num))
  rw [log_div hx.ne' (by norm_num),log_sqrt hm0.le] at hl
  have h4 : log 4 ≤ 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,log_pow]
    norm_num; linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  have hu : log m ≤ √(m:ℝ)-1 := by linarith
  let z := 1+1/√(m:ℝ)
  have hz : 0 < z := add_pos zero_lt_one (div_pos zero_lt_one hx)
  have h := log_le_sub_one_of_pos (inv_pos.mpr hz)
  rw [log_inv] at h
  have hz' : z⁻¹ = √(m:ℝ)/(√(m:ℝ)+1) := by unfold z; field_simp
  rw [hz'] at h
  apply (log_le_log_iff hm0 (pow_pos hz m)).mp
  rw [log_pow]
  refine hu.trans (le_trans ?_ (mul_le_mul_of_nonneg_left
    (show 1-√(m:ℝ)/(√(m:ℝ)+1) ≤ log z by linarith) hm0.le))
  have hpos : 0 < √(m:ℝ)+1 := by linarith
  field_simp; nlinarith

theorem lowerScore (hm : 64 ≤ m) (hr : r ∈ Icc 3 m) :
    (1+score r m)/(m:ℝ) ≤ rate m := by
  have h0 : 0 < m := by omega
  have hs : score r m ^ m ≤ ∑ j ∈ Icc 3 m,score j m ^ m :=
    single_le_sum (fun j _ => pow_nonneg (score_nonneg j m) m) hr
  unfold rate
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply add_le_add le_rfl
  rw [one_div]
  have hh := Real.rpow_le_rpow (pow_nonneg (score_nonneg r m) m) hs
    (inv_nonneg.mpr (Nat.cast_nonneg m))
  rw [Real.pow_rpow_inv_natCast (score_nonneg r m) h0.ne'] at hh
  exact hh

theorem upperScore (hm : 64 ≤ m) (s : ℝ) (hs : 0 ≤ s)
    (h : ∀ r ∈ Icc 3 m,score r m ≤ s) :
    rate m ≤ (1+(1+1/√(m:ℝ))*s)/m := by
  have h0 : 0 < m := by omega
  have hc : (Icc 3 m).card ≤ m := by rw [Nat.card_Icc]; omega
  have hz : 0 ≤ 1+1/√(m:ℝ) := add_nonneg zero_le_one (div_nonneg zero_le_one (sqrt_nonneg _))
  have hl : (∑ j ∈ Icc 3 m,score j m^m) ≤ ((1+1/√(m:ℝ))*s)^m := by
    refine (sum_le_sum fun j hj => pow_le_pow_left₀ (score_nonneg j m) (h j hj) m).trans ?_
    rw [sum_const,nsmul_eq_mul,mul_pow]
    exact mul_le_mul_of_nonneg_right
      ((show ((Icc 3 m).card : ℝ) ≤ m by exact_mod_cast hc).trans (rootBound hm)) (pow_nonneg hs m)
  unfold rate
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply add_le_add le_rfl
  rw [one_div]
  have hh := Real.rpow_le_rpow (sum_nonneg fun j _ => pow_nonneg (score_nonneg j m) m) hl
    (inv_nonneg.mpr (Nat.cast_nonneg m))
  rw [Real.pow_rpow_inv_natCast (mul_nonneg hz hs) h0.ne'] at hh
  exact hh

theorem comparisonOfAdditive {K : ℝ} (hk : 0 ≤ K)
    (h : ∀ m : ℕ, 64 ≤ m → |E m-rate m| ≤ K/m) : Comparison := by
  have hp : 0 < K+1 := by linarith
  refine ⟨1/(K+1),K+1,by exact div_pos zero_lt_one hp,hp,fun m hm => ?_⟩
  have hh := abs_le.mp (h m hm)
  have h1 := mul_le_mul_of_nonneg_left (errorLower (show 2 ≤ m by omega)) hk
  have h2 := mul_le_mul_of_nonneg_left (rate_lower m) hk
  rw [← mul_div_assoc,mul_one] at h1 h2
  refine ⟨?_,by linarith, (h m hm).trans (div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _))⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ hp]; linarith

#print axioms rootBound
#print axioms upperScore
#print axioms lowerScore
#print axioms comparisonOfAdditive


/-- The finite, normalized comparison in Section 7, cleared of denominators. -/
def ScoreComparison : Prop := ∃ K : ℝ, 0 ≤ K ∧ ∀ m r : ℕ, 64 ≤ m → 3 ≤ r → r ≤ m →
    |(m:ℝ)*gap r m-score r m| ≤ K

theorem uniform_eps : UniformRate ↔ ∀ ε : ℝ, 0 < ε →
    ∀ᶠ m : ℕ in atTop, √(m:ℝ)*E m ≤ ε := by
  unfold UniformRate
  rw [Metric.tendsto_nhds]
  constructor
  · intro h ε he
    filter_upwards [h ε he] with m hm
    simp only [Real.dist_eq,sub_zero] at hm
    exact (le_abs_self _).trans hm.le
  · intro h ε he
    filter_upwards [h (ε/2) (by linarith)] with m hm
    have hn : 0 ≤ E m := (gap_nonneg (le_refl 3) m).trans (gap_le (le_refl 3) m)
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (mul_nonneg (sqrt_nonneg _) hn)]
    linarith

theorem rateBound (hu : UniformRate) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ m : ℕ, 64 ≤ m → √(m:ℝ)*E m ≤ L := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (uniform_eps.mp hu 1 zero_lt_one)
  refine ⟨√(N:ℝ)+1,by linarith [sqrt_nonneg (N:ℝ)],fun m _ => ?_⟩
  rcases le_total N m with h|h
  · linarith [hN m h,sqrt_nonneg (N:ℝ)]
  have h1 : E m ≤ 1 := E_le fun r hr =>
    (sub_le_self _ (ratioBounds r m).1).trans (threshold_one hr)
  exact (mul_le_of_le_one_right (sqrt_nonneg _) h1).trans
    ((sqrt_le_sqrt (show (m:ℝ) ≤ N by exact_mod_cast h)).trans (by linarith))

def RootRate : Prop := ∃ L : ℝ, 0 ≤ L ∧ ∀ m : ℕ, 64 ≤ m → √(m:ℝ)*E m ≤ L

theorem matchBounded (hu : RootRate) (hf : ScoreComparison) : Comparison := by
  obtain ⟨K,hk,h⟩ := hf
  obtain ⟨L,hl,hL⟩ := hu
  apply comparisonOfAdditive (show 0 ≤ 1+2*K+L by linarith)
  intro m hm
  have hm' : (64:ℝ) ≤ m := by exact_mod_cast hm
  have hp : 0 < (m:ℝ) := by linarith
  have hs : 1 ≤ √(m:ℝ) := by nlinarith [Real.sq_sqrt hp.le,sqrt_nonneg (m:ℝ)]
  have pos : 0 ≤ E m := (gap_nonneg (le_refl 3) m).trans (gap_le (le_refl 3) m)
  have h1 : E m ≤ rate m + (1+2*K+L)/m := by
    apply uniformUpper (by omega)
    · exact (rate_lower m).trans (le_add_of_nonneg_right (div_nonneg (by linarith) hp.le))
    intro r hr hr'
    have ha := (abs_le.mp (h m r hm hr hr')).2
    have hb := (div_le_iff₀ hp).mp (lowerScore hm (show r ∈ Icc 3 m from mem_Icc.mpr ⟨hr,hr'⟩))
    rw [← sub_le_iff_le_add',le_div_iff₀ hp]
    linarith
  have h2 : rate m ≤ E m + (1+2*K+L)/m := by
    refine (upperScore hm ((m:ℝ)*E m+K) (add_nonneg (mul_nonneg hp.le pos) hk) ?_).trans ?_
    · intro r hr
      obtain ⟨h3,h4⟩ := mem_Icc.mp hr
      linarith [(abs_le.mp (h m r hm h3 h4)).1,mul_le_mul_of_nonneg_left (gap_le h3 m) hp.le]
    have hq : 1/√(m:ℝ)*((m:ℝ)*E m+K) ≤ L+K := by
      rw [div_mul_eq_mul_div,div_le_iff₀ (by linarith : 0 < √(m:ℝ))]
      have he := mul_le_mul_of_nonneg_left (hL m hm) (sqrt_nonneg (m:ℝ))
      rw [← mul_assoc,Real.mul_self_sqrt hp.le] at he
      nlinarith [mul_le_mul_of_nonneg_left hs hk]
    rw [div_le_iff₀ hp,add_mul (E m),div_mul_cancel₀ _ hp.ne']; linarith
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem matchScores (hu : UniformRate) (hf : ScoreComparison) : Comparison :=
  matchBounded (rateBound hu) hf

theorem mainReduction (hu : UniformRate) (hf : ScoreComparison) : MainResult :=
  ⟨matchScores hu hf,hu,fun _ hm => errorLower (by omega)⟩

#print axioms uniform_eps
#print axioms matchScores
#print axioms mainReduction
end
end
end Multipartite
