module
public import Halving
public import ProjectBack
public import Quadratic
namespace Multipartite
open Finset Filter Classical
@[expose] public section
noncomputable section
variable {r n m : ℕ}

namespace Transfer
open Real
theorem denseTransfer {K η : ℝ} (hr : 3 ≤ r) (hm : 0 < m) (hn : 0 < n)
    (hK : 0 < K) (hh : Halves r K) (hη : 0 < η) (hs : η ≤ 1/2000)
    (het : 4*K/√(m:ℝ) ≤ η) (h6 : 1-6/(r:ℝ) ≤ W r m) (h23 : 2/3 ≤ W r m)
    (h1 : W r m + 2000*η ≤ 1) (A : Table r n) (hA : Regular A)
    (hd : ∀ i x j,i ≠ j → W r m+2000*η ≤ avg A i x j) :
    Representable A := by
  apply contract hr hA hη hs
  intro X hx
  have hdom (i x j y) (hij : i ≠ j) : X.val i x j y ≤ A.val i x j y :=
    (hx.2 i x j y hij).2.trans (mul_le_of_le_one_left (A.bounds i x j y).1 (by linarith))
  obtain ⟨k,hk⟩ := exists_nat_gt ((n:ℝ)/(η/4))
  have hl : 0 < sizes m k := by rw [sizesEq];positivity
  have hkl : k ≤ sizes m k := by
    rw [sizesEq]
    exact (Nat.lt_two_pow_self (n := k)).le.trans (Nat.le_mul_of_pos_right _ hm)
  have hsmall : (n:ℝ)/sizes m k ≤ η/4 := by
    have hk' := hk.trans_le (by exact_mod_cast hkl : (k:ℝ) ≤ sizes m k)
    exact (div_le_iff₀ (by positivity)).mpr ((div_lt_iff₀' (by positivity)).mp hk').le
  let f := labels hn (sizes m k)
  let φ : Labels r n (sizes m k) := fun _ => f
  refine projectBack hη.le hs hdom f (fun x =>
    (freqBound hn hl x).trans (hsmall.trans (by linarith))) ?_
  have ho (i : Fin r) : ∃ j : Fin r,i ≠ j := by
    by_cases hi : i.val = 0
    · exact ⟨⟨1,by omega⟩,by simp [Fin.ext_iff,hi]⟩
    exact ⟨⟨0,by omega⟩,by simp [Fin.ext_iff,hi]⟩
  choose other hother using ho
  let d : Sample.Rows r (sizes m k) := fun i x => avg X i (f x) (other i)
  refine descend hr hm hK hη.le het hh (show W r m < W r m+η by linarith)
    (by linarith) (by linarith) (by linarith) k (resample A φ) (resample X φ) d ?_ ?_ ?_ ?_
  · intro i x
    have h2 := hd i (f x) (other i) (hother i)
    have h3 : avg A i (f x) (other i) ≤ 1 :=
      (Sample.mono (fun y => (A.bounds i (f x) (other i) y).2)).trans_eq (Sample.const hn 1)
    have h4 : (1-300*η)*avg A i (f x) (other i) ≤ d i x := by
      change (1-300*η)*Sample.mean (A.val i (f x) (other i)) ≤ _
      rw [← Sample.scale]
      exact Sample.mono fun y => (hx.2 i (f x) (other i) y (hother i)).1
    nlinarith
  · intro i x j hij
    unfold d
    rw [hx.1 i (f x) _ j (hother i) hij]
    exact (pullAvg X hn hl i x j).trans
      (hsmall.trans (le_add_of_nonneg_right (by positivity)))
  · intro i x j y hij
    have hb := hx.2 i (f x) j (f y) hij
    have h2 := A.bounds i (f x) j (f y)
    change 51*η*A.val i (f x) j (f y) ≤ X.val i (f x) j (f y) ∧
      X.val i (f x) j (f y) ≤ 1-51*η*A.val i (f x) j (f y)
    constructor <;> nlinarith [mul_nonneg hη.le h2.1,
      mul_le_mul_of_nonneg_right hs h2.1]
  · exact fun i x j y hij => hdom i (f x) j (f y) hij

theorem samplingBound {K : ℝ} (hr3 : 3 ≤ r) (hm : r ≤ m) (hhm : 64 ≤ m)
    (hK : 0 < K) (hh : Halves r K) :
    √(m:ℝ)*(threshold r-W r m) ≤ 8000*K := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hq : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hs := sqrt_pos.mpr hp
  let η := 4*K/√(m:ℝ)
  have hη : 0 < η := by unfold η;positivity
  have hw := (W_bounds r m).1
  have ht : threshold r ≤ W r m + 2000*η := by
    by_cases h1 : W r m + 2000*η ≤ 1
    · have h2 : η ≤ 1/2000 := by linarith
      have h3 := paletteFloor hr3 hm
      have h4 : 0.71 ≤ W r m := by
        apply le_csSup (show BddAbove (values r m) from ⟨1,valuesBound _ _⟩)
        exact Or.inr ⟨⟨by norm_num,by norm_num⟩,witness r m,fun _ _ _ _ _ _ => rfl,
          fun i x j _ => (le_div_iff₀ hp).mpr (witnessRow hhm i x j),witnessBad hr3 hhm⟩
      have h5 : 1-6/(r:ℝ) ≤ W r m := by
        linarith [show 0 ≤ 3/(r:ℝ) by positivity,show 6/(r:ℝ) = 2*(3/(r:ℝ)) by ring]
      apply threshold_le hr3
      intro n
      rcases A_cases r n with hz|⟨_,G,hb,hf,hbad⟩
      · unfold ratio;rw [hz,Nat.cast_zero,zero_div];linarith
      by_contra! h
      have hn : 0 < n := by
        by_contra! hn
        have h0 : n = 0 := by omega
        simp [h0,ratio] at h
        linarith
      apply hbad
      apply (binary_iff G).mp
      refine denseTransfer hr3 (by omega) hn hK hh hη h2 le_rfl h5 (by linarith) h1 _ ?_ ?_
      · intro i x j k hij hik
        rw [binary_avg,binary_avg,hb i x j k hij hik]
      · intro i x j hij
        rw [binary_avg]
        exact h.le.trans (div_le_div_of_nonneg_right
          (by exact_mod_cast hf i x j hij) (by positivity))
    · linarith [threshold_one hr3]
  refine (mul_le_mul_of_nonneg_left (show threshold r-W r m ≤ 2000*η by linarith)
    hs.le).trans_eq ?_
  unfold η;field_simp;ring

def Discrepancy : Prop := ∀ K : ℝ,0 < K → ∀ᶠ r : ℕ in atTop, Halves r K

theorem growingOfDiscrepancy (hd : Discrepancy) : GrowingParts := by
  intro ε he
  have hp : 0 < ε/8000 := by positivity
  obtain ⟨R,hR⟩ := eventually_atTop.1 (hd _ hp)
  refine ⟨R,?_⟩
  intro r m hr hr3 hm hhm
  have hh := samplingBound hr3 hm hhm hp (hR r (by omega))
  linarith

theorem combine (hs : Sample.Stratified) (hd : Discrepancy) (hc : Formula.Comparisons) :
    MainResult :=
  fromTrace (Sample.fixedOfStrata hs) (growingOfDiscrepancy hd) (Formula.traceOfComparisons hc)

end Transfer
end
end
end Multipartite
