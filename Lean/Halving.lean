module
public import Glue
public import Palette
namespace Multipartite
open Finset Filter Classical
@[expose] public section
noncomputable section
variable {r n m : ℕ}

namespace Transfer
open Real Sample

def Halves (r : ℕ) (K : ℝ) : Prop := ∀ l : ℕ,0 < l → ∀ X : Table r (2*l),
    (∀ i x j,i ≠ j → 1-6/(r:ℝ) ≤ avg X i x j) →
    ∃ P : Split r (2*l) l,∀ s i x j,i ≠ j →
      |avg (resample X (branch P s)) i x j - avg X i (branch P s i x) j| ≤ K/√((2*l:ℕ):ℝ)

theorem budget {K : ℝ} (hK : 0 < K) (hn : 0 < n) :
    4*K/√((2*n:ℕ):ℝ) ≤ 3*K/√(n:ℝ) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  push_cast
  rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  have h : (4:ℝ) ≤ 3*√2 := by nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2),sqrt_nonneg 2]
  field_simp
  linarith

def sizes (m : ℕ) : ℕ → ℕ
  | 0 => m
  | j+1 => 2*sizes m j

theorem sizesEq (m k : ℕ) : sizes m k = 2^k*m := by
  induction k with
  | zero => simp [sizes]
  | succ k h => rw [sizes,h,pow_succ];ring

theorem descend {K η p : ℝ} (hr : 3 ≤ r) (hm : 0 < m) (hK : 0 < K)
    (hη : 0 ≤ η) (het : 4*K/√(m:ℝ) ≤ η) (hh : Halves r K) (hp : W r m < p) (hp' : p ≤ 1)
    (h6 : 1-6/(r:ℝ) ≤ p) (h23 : 2/3 ≤ p)
    (k : ℕ) (B X : Table r (sizes m k)) (d : Rows r (sizes m k))
    (hd : ∀ i x,p+η ≤ d i x)
    (he : ∀ i x j,i ≠ j →
      |d i x - avg X i x j| ≤ η/4+3*K/√(sizes m k:ℝ))
    (hroom : ∀ i x j y,i ≠ j →
      51*η*B.val i x j y ≤ X.val i x j y ∧ X.val i x j y ≤ 1-51*η*B.val i x j y)
    (hdom : ∀ i x j y,i ≠ j → X.val i x j y ≤ B.val i x j y) :
    Near B X (51*η) := by
  induction k
  all_goals
    have limit (k : ℕ) : η/4+3*K/√(sizes m k:ℝ) ≤ η := by
      have hl : m ≤ sizes m k := by rw [sizesEq];exact Nat.le_mul_of_pos_left _ (by positivity)
      have hv := Real.sqrt_le_sqrt (show (m:ℝ) ≤ sizes m k by exact_mod_cast hl)
      have hu := div_le_div_of_nonneg_left (show (0:ℝ) ≤ 3*K by positivity) (by positivity) hv
      simp only [mul_div_assoc] at het hu ⊢
      linarith
    have hs (i x j) (hij : i ≠ j) : p ≤ avg X i x j := by
      have h0 := (abs_le.mp (he i x j hij)).2
      have h1 := h0.trans (limit _); linarith [hd i x]
  case zero =>
      simp only [sizes] at *
      have hb (i x j) (hij : i ≠ j) : 2/3 ≤ avg B i x j :=
        h23.trans ((hs i x j hij).trans (mono fun y => hdom i x j y hij))
      have ht (i x j) (hij : i ≠ j) : |d i x-avg X i x j| ≤ η :=
        (he i x j hij).trans (by simpa only [sizes] using limit 0)
      obtain ⟨U,⟨w,hw,hw'⟩,hu⟩ := denseOutcome hr hm hη ht hb hroom hp hp'
        (fun i x => (le_add_of_nonneg_right hη).trans (hd i x))
      exact ⟨w,hw,fun i x j y hij => by unfold pair;rw [hw' i x j y hij];exact hu i x j y hij⟩
  case succ k ih =>
      have hl : 0 < sizes m k := by rw [sizesEq];positivity
      obtain ⟨P,hP⟩ := hh (sizes m k) hl X (fun i x j hij => h6.trans (hs i x j hij))
      apply glue P
      intro s
      let f := branch P s
      refine ih (resample B f) (resample X f) (fun i x => d i (f i x))
        (fun i x => hd i _) ?_ (fun i x j y hij => hroom i _ j _ hij)
        (fun i x j y hij => hdom i _ j _ hij)
      intro i x j hij
      have h1 := he i (f i x) j hij
      change |_ - _| ≤ η/4 + 3*K/√((2*sizes m k:ℕ):ℝ) at h1
      have h2 := hP s i x j hij
      rw [abs_sub_comm] at h2
      refine (abs_sub_le _ (avg X i (f i x) j) _).trans ((add_le_add h1 h2).trans ?_)
      have h3 := budget hK hl
      simp only [mul_div_assoc] at h3 ⊢
      linarith

end Transfer
end
end
end Multipartite
