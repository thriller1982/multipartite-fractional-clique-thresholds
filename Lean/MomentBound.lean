module
public import DegreesJ
public import Cover
namespace Multipartite
open Finset Filter Classical
@[expose] public section
noncomputable section
variable {r n m : ℕ}

namespace Formula

open MvPolynomial

def MaxMoment : Prop := ∀ (ι : Type) [Fintype ι] [Nonempty ι] (d : ℕ) (P : Poly ι),
    P.totalDegree ≤ d → ∀ z : ι → ℝ, Urn.simplex z →
      (eval z P)^2 ≤ (((2*d+Fintype.card ι).choose (Fintype.card ι)):ℝ) *
        moment (Fintype.card ι) (P^2)

theorem ratiosOfMax (hm : MaxMoment) : RatioBounds := by
  intro r n hr hn t ht ht'
  have hn' : 0 < n := by omega
  let _ : NeZero n := ⟨hn'.ne'⟩
  let _ := labelExists hr hn'
  constructor
  · intro hw x
    apply upperRatio hr hn' ht' hw x
    intro w hs
    have hd := testDegree (affine (r := r) (n := n) t) (affineDegree t) x
    rw [mul_one] at hd
    simpa only [Q,cardLabel] using hm _ _ _ hd w hs
  intro hw
  obtain ⟨w,z,hz,ha,he⟩ := lowerWitness hr hn ht ht' hw
  obtain ⟨x,hx⟩ := evalForm w
  have hb : 0 < eval z (testPoly flatten x) := by
    rw [hx]
    exact pow_pos (lt_of_lt_of_le (by positivity) he) _
  refine ⟨x,?_,?_,?_⟩
  · intro h
    simp [testPoly,h] at hb
  · rw [← cardLabel]
    refine (Urn.rangeMoment _ (l := 0) ?_).2
    intro y hy
    rw [map_pow,hx,evalMix]
    refine ⟨sq_nonneg _,pow_le_one₀ (pow_nonneg (sum_nonneg fun l _ =>
      mul_nonneg (hy.1 l) (ha l).1) _) (pow_le_one₀ (sum_nonneg fun l _ =>
      mul_nonneg (hy.1 l) (ha l).1) ?_)⟩
    exact (sum_le_sum fun l _ => mul_le_of_le_one_right (hy.1 l) (ha l).2).trans_eq hy.2
  · have hd := testDegree flatten flattenDegree x
    have hh := hm _ _ _ hd z hz
    rw [cardWord,hx,← pow_mul,mul_comm (k r n) 2] at hh
    refine (pow_le_pow_left₀ (by positivity) he _).trans (hh.trans_eq ?_)
    rw [mul_comm]
    unfold L k
    rw [show 2*(N r n^6*(2*N r n^4+1))+N r n = N r n+(4*N r n^4+2)*N r n^6 by ring]

end Formula
end
end
end Multipartite
