module
public import DenseLift
namespace Multipartite
open Finset Filter Classical
@[expose] public section
noncomputable section
variable {r n m : ℕ}

namespace Formula

open Transfer

theorem approxDensity (hr : 3 ≤ r) (hn : 0 < n) {A T : Table r n} {η : ℝ}
    (v : Mass r n) (hv : ∀ a,0 ≤ v a)
    (hh : ∀ p : Pair r,∀ a,|av (positions p) v a-atPair T p a| ≤ 70*η*atPair A p a) :
    Approximates A T η := by
  let c := ((n:ℝ)^(r-2))⁻¹
  refine ⟨fun a => c*v a,fun a => mul_nonneg (by unfold c;positivity) (hv a),?_⟩
  have he (i x j y) (h : i < j) : |pair (fun a => c*v a) i x j y-T.val i x j y| ≤ 70*η*A.val i x j y := by
    let a : Word r n := fun k => if k = i then x else y
    have hb := hh ⟨(i,j),h⟩ a
    change |av {i,j} v a-T.val i (a i) j (a j)| ≤ 70*η*A.val i (a i) j (a j) at hb
    rw [avPair hr hn _ _ _ _ h.ne] at hb
    simpa only [pair,← mul_ite_zero,← mul_sum,c,a,ite_true,ite_eq_right h.ne.symm] using hb
  intro i x j y hij
  rcases lt_or_gt_of_ne hij with h|h
  · exact he _ _ _ _ h
  rw [A.symm,T.symm]
  simpa only [pair,and_comm] using he j y i x h

theorem strictThreshold (hr : 3 ≤ r) : threshold r < 1 := by
  let η := min (1/2000:ℝ) (1/(301*amp r))
  let δ := η/(2*(Fintype.card (Pair r):ℝ)+1)
  have h := ampPos r
  have hp : 0 < η := by unfold η;positivity
  have hd : 0 < δ := by unfold δ;positivity
  have ha : amp r*(301*η) ≤ 1 := by
    have h1 := (le_div_iff₀ (by positivity : 0 < 301*amp r)).mp
      (show η ≤ 1/(301*amp r) from min_le_right _ _)
    linarith
  have hk : Fintype.card (Pair r)*(2*δ) ≤ η := by
    have he : δ*(2*(Fintype.card (Pair r):ℝ)+1) = η := div_mul_cancel₀ _ (by positivity)
    linarith
  have h0 : 0 ≤ 1-δ := by
    have he : δ ≤ η := div_le_self hp.le (by simp)
    linarith [show η ≤ 1/2000 from min_le_left _ _]
  refine lt_of_le_of_lt (threshold_le hr (c := 1-δ) ?_) (by linarith)
  intro n
  rcases A_cases r n with hz|⟨_,G,hb,hf,hbad⟩
  · simpa [ratio,hz] using h0
  by_contra! hh
  have hn : 0 < n := by
    by_contra! hn
    simp [ratio,show n = 0 by omega] at hh
    linarith
  have hu (i x j) (hij : i ≠ j) : 1-δ ≤ avg (binary G) i x j := by
    rw [binary_avg]
    exact hh.le.trans (div_le_div_of_nonneg_right (by exact_mod_cast hf i x j hij) (by positivity))
  apply hbad
  apply (binary_iff G).mp
  apply contract hr _ hp (min_le_left _ _)
  · intro T ht
    obtain ⟨v,hv,hh'⟩ := denseLift hr hn G hd.le hp hk ha hu ht
    exact approxDensity hr hn v hv hh'
  intro i x j k hij hik
  rw [binary_avg,binary_avg,hb i x j k hij hik]

end Formula
end
end
end Multipartite
