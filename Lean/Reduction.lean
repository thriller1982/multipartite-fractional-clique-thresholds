module
public import Match
public import Tables
import Mathlib.Order.Filter.Finite
namespace Multipartite
open Finset Filter Classical
@[expose] public section
noncomputable section
variable {r n m : ℕ}

open Formula Real

def RoundingBound : Prop := ∀ r n : ℕ,3 ≤ r → 64 ≤ n →
  W r n-ratio r n ≤ 33/(n:ℝ)

def MomentBound : Prop := ∀ m r : ℕ,64 ≤ m → 3 ≤ r → r ≤ m →
  abs (score r m-(m:ℝ)*|W r (m^2)-W r m|) ≤ 13

def FixedParts : Prop := ∀ r : ℕ,3 ≤ r → ∀ ε : ℝ,0 < ε →
  ∀ᶠ m : ℕ in atTop, √(m:ℝ)*(threshold r-W r m) ≤ ε

def GrowingParts : Prop := ∀ ε : ℝ,0 < ε → ∃ R : ℕ,∀ r m : ℕ,
  R < r → 3 ≤ r → r ≤ m → 64 ≤ m → √(m:ℝ)*(threshold r-W r m) ≤ ε

theorem joinRanges (hf : FixedParts) (hg : GrowingParts) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ r,3 ≤ r → r ≤ m → √(m:ℝ)*(threshold r-W r m) ≤ ε := by
  obtain ⟨R,hR⟩ := hg ε he
  have h : ∀ᶠ m : ℕ in atTop,∀ r ∈ Icc 3 R,√(m:ℝ)*(threshold r-W r m) ≤ ε :=
    (eventually_all_finset _).mpr fun r hr => hf r (mem_Icc.mp hr).1 ε he
  filter_upwards [h,eventually_ge_atTop 64] with m hm hm'
  intro r hr hr'
  rcases le_or_gt r R with h1|h1
  · exact hm r (mem_Icc.mpr ⟨hr,h1⟩)
  · exact hR r m h1 hr hr' hm'

theorem uniformOfSampling (hround : RoundingBound) (hf : FixedParts) (hg : GrowingParts) :
    UniformRate := by
  apply uniform_eps.mpr
  intro ε he
  obtain ⟨N,hN⟩ := exists_nat_gt ((66/ε)^2)
  filter_upwards [joinRanges hf hg (ε/2) (by linarith),eventually_ge_atTop N,
    eventually_ge_atTop 64] with m hm hmN hm'
  have hp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hs := sqrt_pos.2 hp
  have ht : 66/ε < √(m:ℝ) :=
    lt_sqrt_of_sq_lt (hN.trans_le (by exact_mod_cast hmN))
  have hcost : √(m:ℝ)*(33/m) ≤ ε/2 := by
    have hmul := (div_lt_iff₀ he).mp ht
    have heq : √(m:ℝ)*(33/m) = 33/√(m:ℝ) := by field_simp; rw [Real.sq_sqrt hp.le]
    rw [heq,div_le_iff₀ hs]; linarith
  rw [← le_div_iff₀' hs]
  apply E_le
  intro r hr
  rw [le_div_iff₀' hs]
  rcases le_or_gt r m with h1|h1
  · have hh := mul_le_mul_of_nonneg_left (hround r m hr hm') hs.le
    unfold gap; linarith [hm r hr h1]
  · have hh := mul_le_mul_of_nonneg_left ((tailUpper (by omega) h1).trans
      (div_le_div_of_nonneg_right (show (1:ℝ) ≤ 33 by norm_num) hp.le)) hs.le
    linarith

theorem boundedScores (hround : RoundingBound) (hu : RootRate) (hprofile : MomentBound) :
    ScoreComparison := by
  obtain ⟨L,hL,hb⟩ := hu
  refine ⟨L+79,by linarith,?_⟩
  intro m r hm hr hr'
  have hn : 64 ≤ m^2 := by nlinarith
  have hp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hh := (mul_le_mul_of_nonneg_left (gap_le hr (m^2)) (sqrt_nonneg _)).trans (hb (m^2) hn)
  rw [Nat.cast_pow,Real.sqrt_sq hp.le] at hh
  have round (n : ℕ) (hn' : 64 ≤ n) (hmn : m ≤ n) :
      (m:ℝ)*(W r n-ratio r n) ≤ 33 := by
    have he := mul_le_mul_of_nonneg_left (hround r n hr hn') hp.le
    have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    refine he.trans ?_
    rw [← mul_div_assoc,div_le_iff₀ hn0]
    linarith [show (m:ℝ) ≤ n by exact_mod_cast hmn]
  have h0 := mul_nonneg hp.le (gap_nonneg hr m)
  have h1 := mul_le_mul_of_nonneg_left (ratio_le_W r m) hp.le
  have h2 := mul_le_mul_of_nonneg_left (ratio_le_W r (m^2)) hp.le
  have h3 := mul_le_mul_of_nonneg_left (ratio_le hr (m^2)) hp.le
  have h4 := round m hm le_rfl
  have h5 := round (m^2) hn (by nlinarith)
  have ha := abs_le.mp (hprofile m r hm hr hr')
  unfold gap at *
  rcases le_total (W r m) (W r (m^2)) with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at ha
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · rw [abs_of_nonpos (sub_nonpos.mpr h)] at ha
    have h6 := mul_le_mul_of_nonneg_left h hp.le
    exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem scoreOfMoments (hround : RoundingBound) (hu : UniformRate) (hprofile : MomentBound) :
    ScoreComparison := boundedScores hround (rateBound hu) hprofile

theorem rateReduction (hround : RoundingBound) (hf : FixedParts) (hg : GrowingParts)
    (hprofile : MomentBound) : MainResult := by
  have hu := uniformOfSampling hround hf hg
  exact mainReduction hu (scoreOfMoments hround hu hprofile)

#print axioms uniformOfSampling
#print axioms scoreOfMoments
#print axioms rateReduction
end
end
end Multipartite
